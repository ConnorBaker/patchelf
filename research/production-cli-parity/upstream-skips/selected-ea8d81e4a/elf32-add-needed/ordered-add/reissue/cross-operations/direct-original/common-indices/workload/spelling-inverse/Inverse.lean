import Patchelf.CLI.Flags

namespace Patchelf.CLI.Inverse
open Patchelf.Elf ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem cached {xs : List ByteArray} (fn : ByteArray → List Nat) (n : ByteArray) (h : n ∈ xs) :
    (xs.map (fun k => (k,fn k))).lookup n = some (fn n) := by
  induction xs with
  | nil => simp at h
  | cons k ks ih =>
    by_cases eq : n = k
    · subst k; simp
    · have ne : (n == k) = false := by simpa
      simpa [List.lookup_cons,ne] using ih (by simpa [eq] using h)

theorem supply (xs : List ((Nat × Nat) × Nat)) (goal : List ByteArray)
    (fn : ByteArray → List Nat) (size : Nat) :
    ((xs.zip goal).map fun ((_,i),n) =>
      (i*size, ((goal.eraseDups.map fun k => (k,fn k)).lookup n).getD [])) =
    ((xs.zip goal).map fun ((_,i),n) => (i*size,fn n)) := by
  apply List.map_congr_left
  intro ⟨⟨r,i⟩,n⟩ mem
  dsimp only
  rw [cached fn n (List.mem_eraseDups.mpr (List.of_mem_zip mem).2)]
  rfl
def named (src : ByteArray) (f : ClassView.Format) (pos : Nat)
    (rows : Array OrderedAdd.Row) (old : List (Nat × ByteArray)) (e : OrderedAdd.DependencyEdit) :
    Except String (List NeededIndex.Slot) := do
  let slots := rows.zipIdx.toList.filter (fun (r,_) => r.1 == 1)
  let goal := e.apply (old.map Prod.snd)
  let keep := fun (r : OrderedAdd.Row) => r.1 != 1 || (old.lookup r.2).any (fun n => (e.change n).isSome)
  let shrink := slots.length != goal.length
  let kept := if shrink then rows.filter keep else rows
  let chosen := kept.zipIdx.toList.filter (fun (r,_) => r.1 == 1)
  ClassView.need (chosen.length == goal.length && slots.map (·.1.2) == old.map Prod.fst)
    "different dependency row count"
  let indices := fun (name : ByteArray) =>
    let exactIds := (old.filter (·.2 == name)).map Prod.fst
    let suffixIds := old.filterMap fun (j,oldName) => if NeededReplacement.isSuffix oldName name then
      some (j+(oldName.size-name.size)) else none
    exactIds++suffixIds
  let byName := goal.eraseDups.map fun name => (name,indices name)
  let options := (chosen.zip goal).map fun ((_,i),name) =>
    (i*f.dynamic.size,(byName.lookup name).getD [])
  if !shrink then return options.map fun (offset,ids) => .inr (pos+offset,ids)
  let span : ClassView.Span := ⟨pos,(rows.size+1)*f.dynamic.size⟩
  let data := span.bytes src
  let compact ← ClassView.DynamicRows.assignments data f ⟨⟨0,span.len⟩,rows⟩ (fun r => pure (keep r))
  let table := StoredNeeded.emit data compact
  let ws ← options.mapM (NeededIndex.firstWord table f)
  return [.inl (span,StoredNeeded.emit table ws)]

theorem preserved : named src f pos rows old e = neededSlots src f pos rows old e := by
  simp only [named,neededSlots,supply]
end Patchelf.CLI.Inverse
