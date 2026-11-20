import NameCells
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
namespace Patchelf.Research.ForceRole

theorem spelling_of_lookup (read : (StringTable.mk (poolCells src ws area)).lookup i = some b) :
    Spelling src ws area i b := by
  let pool := poolCells src ws area
  have size : pool.size=area.len := Array.size_ofFn
  obtain ⟨stop,chars⟩ := StringTable.lookup_window read
  change pool[i+b.size]?=some 0 at stop
  change pool.extract i (i+b.size)=b at chars
  obtain ⟨bound,zero⟩ := getElem?_eq_some_iff.mp stop
  have stored : pool.extract i (i+b.size+1)=b.push 0 := by
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract,ByteArray.size_push,Nat.min_eq_left (by omega)]; omega
    · intro k h hb
      rw [ByteArray.getElem_extract]
      have hk : k < b.size+1 := by simpa only [ByteArray.size_push] using hb
      by_cases before : k<b.size
      · rw [show (b.push 0)[k]'hb = b[k]'before from Array.getElem_push_lt before]
        have old := congrArg (fun bytes : ByteArray => bytes[k]?) chars
        change (pool.extract i (i+b.size))[k]?=b[k]? at old
        rw [DormantFrame.extract_at _ _ _ _ (by omega),getElem?_pos pool (i+k) (by omega), getElem?_pos b k before,Option.some.injEq] at old
        exact old
      · have last : k=b.size := by omega
        subst k
        exact zero.trans Array.getElem_push_eq.symm
  have clean := Option.some.inj ((StringTable.lookup_of_stored_bytes _ _ _ stored).symm.trans read)
  refine ⟨by omega,clean,?_⟩
  intro k
  have width := k.isLt
  simp only [ByteArray.size_push] at width
  have atK := congrArg (fun bytes : ByteArray => bytes[k.val]?) stored
  change (pool.extract i (i+b.size+1))[k.val]?=(b.push 0)[k.val]? at atK
  rw [DormantFrame.extract_at _ _ _ _ (by omega),getElem?_pos pool (i+k.val) (by omega),getElem?_pos (b.push 0) k.val k.isLt,Option.some.injEq] at atK
  simpa [pool,poolCells,ByteArray.getElem_eq_getElem_data,Array.getElem_ofFn] using atK

end Patchelf.Research.ForceRole

namespace Patchelf.Research.ForceRole
local instance (src : ByteArray) (ws : Words) (s : Span) (i : Nat) (b : ByteArray) :
    Decidable (Spelling src ws s i b) := by unfold Spelling; infer_instance

/-- Original resources at each distinct physical pool. The final reader is absent from this condition. -/
def RowRights (src : ByteArray) (xs ys : Words) (old fresh : Span) (text : ByteArray) (r : Nat × Nat) : Prop :=
  pathStringTag r.1=true → if pathTag r.1 then Spelling src ys fresh r.2 text
      else ∃ b, Spelling src xs old r.2 b ∧ Spelling src ys fresh r.2 b

/-- Every numbered occurrence is quantified independently. -/
def Covered (src : ByteArray) (xs ys : Words) (old fresh : Span)
    (rows : Array (Nat × Nat)) (text : ByteArray) : Prop := ∀ r∈rows, RowRights src xs ys old fresh text r

theorem covered_iff :
    Covered src xs ys old fresh rows text ↔
      Readable (poolCells src xs old) rows ∧ Expected (poolCells src xs old) (poolCells src ys fresh) text rows := by
  constructor
  · intro rights
    constructor
    · intro r mem registered retained
      have atRow := rights r mem registered
      rw [if_neg (by simp [retained])] at atRow
      obtain ⟨_,a,_⟩ := atRow
      simp [a.lookup]
    · intro r mem registered
      have atRow := rights r mem registered
      cases path : pathTag r.1 with
      | true => exact (show Spelling src ys fresh r.2 text from by simpa [path] using atRow).lookup
      | false =>
        obtain ⟨b,a,z⟩ := (show ∃ b, Spelling src xs old r.2 b ∧ Spelling src ys fresh r.2 b from by simpa [path] using atRow)
        simp [a.lookup,z.lookup]
  · rintro ⟨read,expect⟩ r mem registered
    have eq := expect r mem registered
    split
    next yes => exact spelling_of_lookup (by simpa [yes] using eq)
    next no =>
      have has := read r mem registered (by simpa using no)
      cases h : (StringTable.mk (poolCells src xs old)).lookup r.2 with
      | none => simp [h] at has
      | some b => exact ⟨b,spelling_of_lookup h,spelling_of_lookup (by simpa [no,h] using eq)⟩

/-- Reuse the already selected old value. The new pool is never scanned here. -/
def rowCheck (src text oldPool : ByteArray) (xs ys : Words) (old fresh : Span) (r : Nat × Nat)
    (oldEq : poolCells src xs old=oldPool) : Except String (PLift (RowRights src xs ys old fresh text r)) :=
  if tag : pathStringTag r.1=true then
    if path : pathTag r.1=true then
      if yes : Spelling src ys fresh r.2 text then .ok ⟨fun _ => by simpa [path] using yes⟩
      else .error "requested path bytes or terminator are not covered"
    else match orig : (StringTable.mk oldPool).lookup r.2 with
      | none => .error "unreadable original retained reference"
      | some b => if yes : Spelling src ys fresh r.2 b then
          .ok ⟨fun _ => by rw [if_neg path]; exact ⟨b,spelling_of_lookup (oldEq ▸ orig),yes⟩⟩
        else .error "retained reference crosses an incompatible assignment"
  else .ok ⟨fun h => False.elim (tag h)⟩

theorem rowCheck_admits (oldEq : poolCells src xs old=oldPool)
    (rights : RowRights src xs ys old fresh text r) :
    (rowCheck src text oldPool xs ys old fresh r oldEq).isOk=true := by
  unfold rowCheck
  split
  next tag =>
    have needed := rights tag
    split
    next path => rw [if_pos path] at needed; rw [dif_pos needed]; rfl
    next path =>
      rw [if_neg path] at needed
      obtain ⟨b,earlier,later⟩ := needed
      have hz := earlier.lookup
      rw [oldEq] at hz
      split
      next impossible => rw [hz] at impossible; contradiction
      next x same => cases Option.some.inj (hz.symm.trans same); rw [dif_pos later]; rfl
  next => rfl
end Patchelf.Research.ForceRole
