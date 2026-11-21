import Patchelf.CLI.Flags
import Std.Data.HashMap.Lemmas

namespace Patchelf.CLI.InverseImage
open Patchelf.Elf ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem offers (xs : List ((Nat × Nat) × Nat)) (goal : List ByteArray)
    (indices : ByteArray → List Nat) (size : Nat) :
    ((xs.zip goal).map fun ((_,i),name) =>
      (i*size, ((Std.HashMap.unitOfList goal).map fun k _ => indices k)[name]?.getD [])) =
    ((xs.zip goal).map fun ((_,i),name) => (i*size,indices name)) := by
  apply List.map_congr_left
  intro ⟨⟨r,i⟩,name⟩ h
  simp [List.of_mem_zip h |>.2]

def projected (src : ByteArray) (f : ClassView.Format) (pos : Nat)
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
  let byName := (Std.HashMap.unitOfList goal).map fun name _ =>
    let exactIds := (old.filter (·.2 == name)).map Prod.fst
    let suffixIds := old.filterMap fun (j,oldName) => if NeededReplacement.isSuffix oldName name then
      some (j+(oldName.size-name.size)) else none
    exactIds++suffixIds
  let options := (chosen.zip goal).map fun ((_,i),name) =>
    (i*f.dynamic.size,byName[name]?.getD [])
  if !shrink then return options.map fun (offset,ids) => .inr (pos+offset,ids)
  let span : ClassView.Span := ⟨pos,(rows.size+1)*f.dynamic.size⟩
  let data := span.bytes src
  let compact ← ClassView.DynamicRows.assignments data f ⟨⟨0,span.len⟩,rows⟩ (fun r => pure (keep r))
  let table := StoredNeeded.emit data compact
  let ws ← options.mapM (NeededIndex.firstWord table f)
  return [.inl (span,StoredNeeded.emit table ws)]

theorem preserved : projected src f pos rows old e = neededSlots src f pos rows old e := by
  simp only [projected,neededSlots,offers]
end Patchelf.CLI.InverseImage
