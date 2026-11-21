import PrioritySelection
import ElectionNames
import MappedTableCapture
import MappedElection
import EarlierStored
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace Mixed
deriving instance DecidableEq for Format
private theorem bound {a : Except String α} {k : α → Except String β} (h : a >>= k = .ok z) :
    ∃ x, a = .ok x ∧ k x = .ok z := by cases a <;> simp_all [bind,Except.bind]
private theorem first_mapped {v : View} (h : v.stringRoles b = .ok xs)
    (hl : v.i386Pages b = some ls) (orig : v.i386ProgramRoles b ls = .ok (o::os))
    (read : v.mappedRefs b ls o = .ok refs) : xs[1]? = some refs := by
  unfold View.stringRoles at h
  obtain ⟨linked,_,h⟩ := bound h
  simp only [hl,orig,List.mapM_cons,read,okBind] at h
  obtain ⟨rest,inner,h⟩ := bound h
  obtain ⟨tail,_,eq⟩ := bound inner
  cases eq
  cases h
  rfl

/-- A source support that a nominal-index write cannot change. If that
mapped role needs a different dependency, its original names refute the
enclosing substitution check on every emission licensed by this support. -/
def staysOld (src : ByteArray) (ws : Words) (ps : List Names) (req : Option (Nat × ByteArray)) :
    Except String (PLift (∀ s, elect src = .ok (some s) →
      checkElected (some s) (emit src ws) ps ≠ .ok ())) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨f,hf⟩ ← marked (identify src)
  match hl : v.i386Pages src with
  | none => throw "missing i386 mapped role"
  | some ls =>
    let ⟨origins,ho⟩ ← marked (v.i386ProgramRoles src ls)
    let o::os := origins | throw "missing main role"
    let ⟨ss,frame⟩ ← MappedTableFrame.capture v src ls o
    let ⟨refs,rr⟩ ← marked (v.mappedRefs src ls o)
    let ⟨source,er⟩ ← marked (elect src)
    let some a := source | throw "missing replacement role"
    let ⟨(),fix⟩ ← marked (fixedPath a req ps)
    if h : f = v.format ∧ Licensed src ws (MappedElection.support src v) ∧ Licensed src ws ss ∧
        (observePathRole refs).request req ps ≠ observePathRole refs then
      let ⟨oldView,newLayers,newOrigins⟩ := MappedElection.selectors src ws v (h.1 ▸ hf) hv h.2.1
      have target : v.mappedRefs (emit src ws) ls o = .ok refs := by
        unfold View.mappedRefs at rr ⊢; rw [MappedTableFrame.same frame h.2.2.1]; exact rr
      return ⟨by
        intro s before ran
        rw [er] at before; cases before
        obtain ⟨old,fresh,left,right,action⟩ := published_roles er fix ran
        rw [hv,okBind] at left
        rw [oldView,okBind] at right
        have lo := first_mapped left hl ho rr
        have hi := first_mapped right ((newLayers).trans hl) ((newOrigins ls).trans ho) target
        have atOne := congrArg (fun l : List (PathRoleValue ByteArray) => l[1]?) action
        simp only [List.getElem?_map,lo,hi,Option.map_some,Function.comp_apply,Option.some.injEq] at atOne
        exact h.2.2.2 atOne.symm⟩
    else throw "nominal support cannot refute the changed mapped name"
def nominalInadequate (b : ByteArray) (ps : List Names) (req : Option (Nat × ByteArray)) :
    Except String (PLift (∃ d, foreignStored b ps = .ok d ∧
      ∀ s, elect b = .ok (some s) → checkElected (some s) d ps ≠ .ok ())) := do
  let ⟨ws,eq⟩ ← storedPlan b ps
  let ⟨reject⟩ ← staysOld b ws ps req
  return ⟨⟨emit b ws,eq,reject⟩⟩
end Mixed
#print axioms Mixed.nominalInadequate
