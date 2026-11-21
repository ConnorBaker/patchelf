import RetainMode
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual
private def mark (a : Except String α) : Except String {x // a=.ok x} :=
  match a with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

def retainSource (s : ModeWitness.Source src text tag) (c : Capture s) (mode : tag=15 ∨ tag=29) :
    Except String (PLift (retainMipsRoles src (emit src s.ws) (some (setPathRefs tag none))=.ok ())) := do
  if mips : linuxMips32 src=true then
    let ⟨old,original⟩ ← mark (s.v.mipsRoles src false)
    if unique : (List.finRange old.length).all (fun i => decide (old.lookup old[i].1=some old[i].2)) then
      return ⟨retained s c mode mips old original (by
        intro p r member
        obtain ⟨i,hi,eq⟩ := List.getElem_of_mem member
        have h := of_decide_eq_true ((List.all_eq_true.mp unique) ⟨i,hi⟩ (List.mem_finRange _))
        change old.lookup old[i].1=some old[i].2 at h
        simpa only [eq] using h)⟩
    throw "original MIPS page values have duplicate selectors"
  throw "original is not Linux MIPS32"
end ModeVirtual
#print axioms ModeVirtual.retainSource
