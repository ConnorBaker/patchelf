import FilteredNames
import Names
open Patchelf Elf ClassView OrderedAdd StoredNeeded I386Image
namespace CompiledDependencies
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
local instance : DecidableEq LoadPages := fun a b => by cases a; cases b; simp only [LoadPages.mk.injEq]; infer_instance

def maskAt (xs : List (Nat × ByteArray)) (drop : ByteArray) (i : Nat) :=
  (xs.lookup i).any (· != drop)

def mapSide (src : ByteArray) (ls : List LoadPages) (old fresh : Array Row)
    (drop : ByteArray) (a b : List (Nat × ByteArray)) (seen : mappedNames src ls old=.ok a)
    (now : mappedNames src ls fresh=.ok b) : Except String (PLift (b=a.filter (·.2 != drop))) := do
  let mask := maskAt a drop
  let ⟨base⟩ ← demand (addressOf fresh=addressOf old) "string pointer moved"
  let ⟨keys⟩ ← demand (offsetsOf fresh=(offsetsOf old).filter mask) "source row indexing differs"
  let ⟨agree⟩ ← demand (∀ p∈a, mask p.1=(p.2 != drop)) "source index names differ"
  return ⟨Except.ok.inj (now.symm.trans (mapped_filtered src ls old fresh mask drop a base keys seen agree))⟩

def removeAction (drop : ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] [drop] []).apply xs = xs.filter (· != drop) := by
  simp [DependencyEdit.request,DependencyEdit.apply,addedDynamicStrings,prependNeededStrings,nameSet,rename]
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x=drop <;> simp_all [List.filterMap_cons,Bool.not_eq_true, bne]

theorem forgetKeys (xs : List (Nat × ByteArray)) (drop : ByteArray) :
    (xs.filter (·.2 != drop)).map Prod.snd = (DependencyEdit.request [] [drop] []).apply (xs.map Prod.snd) := by
  rw [removeAction,List.filter_map]; rfl

def roster (src drop raw : ByteArray) (o : Seen src [] q oldFixed oldLive raw)
    (z : Seen src ws q newFixed newLive raw) :
    Except String (PLift (z.readings=o.readings.map (DependencyEdit.request [] [drop] []).apply)) := do
  let ⟨world⟩ ← demand (o.layers=z.layers) "source load pages changed"
  let ⟨fix⟩ ← mapSide src o.layers oldFixed newFixed drop o.names z.names o.originalFixed (world ▸ z.originalFixed)
  let ⟨live⟩ ← mapSide src o.layers oldLive newLive drop o.live z.live o.originalLive (world ▸ z.originalLive)
  let ⟨keys⟩ ← demand (CacheRemoval.enrolled newLive (· == 1)=
    (CacheRemoval.enrolled oldLive (· == 1)).filter (CacheRemoval.keepKey raw [drop])) "source linked indices differ"
  let ⟨tags⟩ ← demand (∀ x∈o.linked,x.1=1) "linked source selector"
  have linked := Except.ok.inj (z.originalLinked.symm.trans (CacheRemoval.refs_removed raw [drop] oldLive newLive _ o.originalLinked keys))
  have filtered : (keptDynamicStrings [drop] false o.linked).toList=o.linked.toList.filter (·.2 != drop) := by
    unfold keptDynamicStrings
    rw [Array.toList_filter]
    apply List.filter_congr
    intro x h
    by_cases hn : x.2=drop <;> simp [tags x (by simpa using h),bne,hn]
  return ⟨by rw [o.roster,z.roster,fix,live,linked,filtered,forgetKeys,forgetKeys,forgetKeys]; rfl⟩
end CompiledDependencies
#print axioms CompiledDependencies.roster
