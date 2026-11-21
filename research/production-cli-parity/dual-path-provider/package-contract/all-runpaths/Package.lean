import SourceAction

namespace PackageRpath.Action
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage

structure Meaning (src wanted out : ByteArray) : Prop where
  reads : ∃ old, RetagPackage.read src = .ok old ∧ linkedRead src = .ok old ∧
    RetagPackage.read out = .ok (old.map promote) ∧ linkedRead out = .ok (old.map promote) ∧
    SelectedPath.active (old.map promote) = some (15,wanted)

private def finish (r : Rights src [] old) (last : finalText old.toList = some wanted)
    (l : Licensed src (tagWords r.head r.rows) (support r))
    (p : Prefix src (tagWords r.head r.rows) (support r) r.head (r.rows.map promote)) :
    {out // Meaning src wanted out} :=
  let target := repaired r l p
  ⟨emit src (tagWords r.head r.rows),⟨old,r.fresh,r.linked,target.fresh,target.linked,by
    have active := allActive old.toList
    rw [last] at active
    simpa [← Array.toList_map] using active⟩⟩

def use (src wanted : ByteArray) (old : Array (Nat × ByteArray)) (r : Rights src [] old) :
    Except String {out // Meaning src wanted out} :=
  if last : finalText old.toList = some wanted then
    if l : Licensed src (tagWords r.head r.rows) (support r) then
      match prefix? src (tagWords r.head r.rows) (support r) r.head (r.rows.map promote) with
      | some p => .ok (finish r last l p.down)
      | none => .error "active rows outside licensed scalar fields"
    else .error "tag conflicts with retained source bytes"
  else .error "final original path occurrence has another spelling or is absent"

def construct (src wanted : ByteArray) : Except String {out // Meaning src wanted out} :=
  match original src with
  | .ok ⟨(),old,r⟩ => use src wanted old r
  | .error msg => .error msg

structure Resources (src wanted : ByteArray) where
  old : Array (Nat × ByteArray)
  r : Rights src [] old
  source : original src = .ok ⟨(),old,r⟩
  last : finalText old.toList = some wanted
  license : Licensed src (tagWords r.head r.rows) (support r)
  fields : (prefix? src (tagWords r.head r.rows) (support r) r.head (r.rows.map promote)).isSome

theorem fromOriginal (q : Resources src wanted) :
    ∃ out, construct src wanted = .ok out ∧ out.val = emit src (tagWords q.r.head q.r.rows) := by
  obtain ⟨pref,h⟩ := Option.isSome_iff_exists.mp q.fields
  unfold construct
  rw [q.source]
  simp only [use,dif_pos q.last,dif_pos q.license,h]
  exact ⟨_,rfl,rfl⟩

end PackageRpath.Action
#print axioms PackageRpath.Action.fromOriginal
