module
import all Init.Data.Array.Basic
public import Patchelf.CLI.PathOccurrences
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI.PathOccurrences
namespace OccurrenceOrder
def normalized (rows : PathStrings) := let p := observePathRole rows; p.retained ++ p.paths
def requested (raw : ByteArray) (force : Bool) (rows : PathStrings) :=
  let p := (observePathRole rows).setPath (if force then 15 else 29) (some raw) raw.isEmpty
  p.retained ++ p.paths

private theorem splitSizes (p : α → Bool) (a : Array α) :
    (a.partition p).1.size = (a.filter p).size ∧
      (a.partition p).2.size + (a.partition p).1.size = a.size := by
  let step := fun (x : α) (b : MProd (Array α) (Array α)) =>
    if p x then pure (f := Id) (ForInStep.yield (α := MProd (Array α) (Array α)) ⟨b.fst.push x,b.snd⟩)
    else pure (f := Id) (ForInStep.yield ⟨b.fst,b.snd.push x⟩)
  have loop (l : List α) (b : MProd (Array α) (Array α)) :
      let r := (forIn l b step).run
      r.fst.size = b.fst.size + (l.filter p).length ∧
      r.snd.size + r.fst.size = b.snd.size + b.fst.size + l.length := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih =>
      cases test : p x <;> simp [step, test] at * <;> first
      | have := ih ⟨b.fst.push x,b.snd⟩; simp at this; omega
      | have := ih ⟨b.fst,b.snd.push x⟩; simp at this; omega
  have h := loop a.toList ⟨#[], #[]⟩
  simp only [Array.forIn_toList, Array.size_empty, Nat.zero_add, Array.length_toList] at h
  rw [← Array.toList_filter, Array.length_toList] at h
  exact h

theorem normSize (rows : PathStrings) : (normalized rows).size = rows.size :=
  (Array.size_append ..).trans (splitSizes (fun (r : Nat × Option ByteArray) => pathTag r.1) rows).2

theorem shortOfMany (rows : PathStrings) (hm : (paths rows).size > 1) (raw : ByteArray) (force : Bool) :
    (requested raw force rows).size < rows.size := by
  obtain ⟨count,sz⟩ := splitSizes (fun (r : Nat × Option ByteArray) => pathTag r.1) rows
  unfold paths at hm
  simp only [requested, observePathRole, PathRoleValue.setPath, Array.size_append]
  split <;> simp <;> omega
