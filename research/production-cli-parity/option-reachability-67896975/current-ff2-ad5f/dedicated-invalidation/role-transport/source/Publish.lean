import RemovalEntry
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded I386Image
set_option linter.unusedSimpArgs false
namespace CacheRemoval
local instance : DecidableEq LoadPages := fun a b => by
  cases a; cases b
  simp only [LoadPages.mk.injEq]; infer_instance
private local instance : ReflBEq ByteArray where
  rfl := by intro a; cases a with | mk arr => exact beq_self_eq_true arr
abbrev World := Nat × List LoadPages × List Nat
abbrev WorldValue := Nat × List Obs
def pairMap (xs : List α) (old : α → Except String β) (fresh : α → Except String γ)
    (action : β→γ) (pair : ∀ a, Except String {b // old a=.ok b ∧ fresh a=.ok (action b)}) :
    Except String {bs // xs.mapM old=.ok bs ∧ xs.mapM fresh=.ok (bs.map action)} := do
  match xs with
  | [] => return ⟨[],rfl,rfl⟩
  | x::xs =>
    let ⟨b,l,r⟩ ← pair x
    let ⟨bs,ls,rs⟩ ← pairMap xs old fresh action pair
    return ⟨b::bs,by rw [List.mapM_cons,l,ls]; rfl,by rw [List.mapM_cons,r,rs]; rfl⟩

abbrev collect (v : View) (bs : ByteArray) (w : World) : Except String WorldValue := do
  return (w.1,←w.2.2.mapM (ModeVirtual.entry v bs w.1 w.2.1))
def change (names : List ByteArray) (x : WorldValue) : WorldValue := (x.1,x.2.map (act names))

private theorem lookup {xs : List WorldValue} (keys : (xs.map Prod.fst).Nodup) (names)
    (x : WorldValue) (mem : x∈xs) :
    (xs.map (change names)).lookup x.1=some (x.2.map (act names)) := by
  induction xs with
  | nil => contradiction
  | cons h t ih =>
    rw [List.map_cons,List.nodup_cons] at keys
    rcases List.mem_cons.mp mem with eq|hm
    · subst x; simp [change,List.lookup]
    · have ne : x.1≠h.1 := by
        intro e; exact keys.1 (e ▸ List.mem_map_of_mem (f:=Prod.fst) hm)
      simpa [change,List.lookup,show (x.1==h.1)=false from beq_eq_false_iff_ne.mpr ne] using ih keys.2 hm

def publication (src : ByteArray) (ws : Words) (names : List ByteArray) :
    Except String (PLift (∀ a opts, CLI.publishedMipsRoles a opts src (emit src ws)
      (some (keptDynamicStrings names false))=.ok ())) := do
  let ⟨v,seen⟩ ← getRead (view src)
  let p := model src ws v.format
  let ⟨g⟩ ← p.enroll
  let oldProgram := fun i => v.format.field src v.format.program (v.phBase i)
  let ⟨worlds,olde⟩ ← getRead (phtWorlds v oldProgram .both)
  let ⟨projected,newe⟩ ← getRead (phtWorlds p.v p.ph .both)
  let ⟨geometry⟩ ← demand (projected=worlds) "loader pages or origins change"
  let pair (w : World) : Except String {b // collect v src w=.ok b ∧ collect p.v (emit src ws) w=.ok (change names b)} := do
    let ⟨bs,old,fresh⟩ ← pairMap w.2.2 _ _ _ (entryPair v src ws names g w.1 w.2.1)
    return ⟨(w.1,bs),by unfold collect; rw [old]; rfl,by unfold collect; rw [fresh]; rfl⟩
  let ⟨values,old,fresh⟩ ← pairMap worlds _ _ _ pair
  let ⟨keys⟩ ← demand ((values.map Prod.fst).Nodup) "duplicate original page"
  have source : v.mipsRoles src false=.ok values := by
    rw [ModeVirtual.mipsRoles_entry]; unfold View.worldValues; dsimp only; rw [olde]; exact old
  have target : p.v.mipsRoles (emit src ws) false=.ok (values.map (change names)) := by
    rw [ModeVirtual.mipsRoles_entry]; unfold View.worldValues
    have nw := (programs g .both).trans newe
    rw [show p.out=emit src ws from fixed_out,geometry] at nw
    dsimp only; rw [nw]; exact fresh
  have cmp : (values.all fun (page,roles) => ((values.map (change names)).lookup page).any fun actual =>
    actual == roles.map (fun (word,refs) => (word,keptDynamicStrings names false refs)))=true := by
    apply List.all_eq_true.mpr
    intro x hx; rcases x with ⟨k,l⟩
    dsimp only
    rw [show ((values.map (change names)).lookup k)=_ from lookup keys names (k,l) hx]
    exact beq_self_eq_true _
  have viewAfter : view (emit src ws)=.ok p.v := by simpa only [show p.out=emit src ws from fixed_out] using p.parsed g
  have done_ : retainMipsRoles src (emit src ws) (some (keptDynamicStrings names false))=.ok () := by
    unfold retainMipsRoles
    cases linuxMips32 src <;> simp [seen,viewAfter,source,target,cmp,need,bind,Except.bind,pure,Except.pure]
  return ⟨by intro a opts; unfold CLI.publishedMipsRoles; rw [done_]; rfl⟩
#print axioms publication
end CacheRemoval
