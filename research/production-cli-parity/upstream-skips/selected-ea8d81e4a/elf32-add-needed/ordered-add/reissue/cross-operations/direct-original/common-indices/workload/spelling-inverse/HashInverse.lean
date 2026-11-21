import Inverse
import Std.Data.HashMap.Lemmas

namespace Patchelf.CLI.Inverse
open Patchelf.Elf ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem inHash {xs : List ByteArray} (fn : ByteArray → List Nat) (n : ByteArray) (h : n ∈ xs) :
    (Std.HashMap.ofList (xs.map fun k => (k,fn k)))[n]? = some (fn n) := by
  have eq := cached fn n (List.mem_reverse.mpr h)
  simp only [List.lookup_eq_findSome?] at eq
  rw [Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.getElem?_insertMany_list,
    List.findSomeRev?_eq_findSome?_reverse, ← List.map_reverse]
  simp only [Std.HashMap.getElem?_empty,Option.or_none]
  have flip (p : ByteArray × List Nat) : (p.1 == n) = (n == p.1) := by
    exact BEq.comm
  simpa only [flip] using eq

theorem supplyHash (xs : List ((Nat × Nat) × Nat)) (goal : List ByteArray)
    (fn : ByteArray → List Nat) (size : Nat) :
    ((xs.zip goal).map fun ((_,i),n) =>
      (i*size, (Std.HashMap.ofList (goal.eraseDups.map fun k => (k,fn k)))[n]?.getD [])) =
    ((xs.zip goal).map fun ((_,i),n) => (i*size,fn n)) := by
  apply List.map_congr_left
  intro ⟨⟨r,i⟩,n⟩ mem
  dsimp only
  rw [inHash fn n (List.mem_eraseDups.mpr (List.of_mem_zip mem).2)]
  rfl
def hashed (src : ByteArray) (f : ClassView.Format) (pos : Nat)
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
  let byName := Std.HashMap.ofList (goal.eraseDups.map fun name => (name,indices name))
  let options := (chosen.zip goal).map fun ((_,i),name) =>
    (i*f.dynamic.size,byName[name]?.getD [])
  if !shrink then return options.map fun (offset,ids) => .inr (pos+offset,ids)
  let span : ClassView.Span := ⟨pos,(rows.size+1)*f.dynamic.size⟩
  let data := span.bytes src
  let compact ← ClassView.DynamicRows.assignments data f ⟨⟨0,span.len⟩,rows⟩ (fun r => pure (keep r))
  let table := StoredNeeded.emit data compact
  let ws ← options.mapM (NeededIndex.firstWord table f)
  return [.inl (span,StoredNeeded.emit table ws)]

theorem hash_preserved : hashed src f pos rows old e = neededSlots src f pos rows old e := by
  simp only [hashed,neededSlots,supplyHash]
end Patchelf.CLI.Inverse
