module
import Patchelf.Elf.PathRoleRequest
public import Patchelf.CLI.PathOccurrences
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI.PathOccurrences
namespace OccurrenceOrder
def normalized (rows : PathStrings) := let p := observePathRole rows; p.retained ++ p.paths
def requested (raw : ByteArray) (force : Bool) (rows : PathStrings) :=
  let p := (observePathRole rows).setPath (if force then 15 else 29) (some raw) raw.isEmpty
  p.retained ++ p.paths

theorem normSize (rows : PathStrings) : (normalized rows).size = rows.size := by
  have h := (List.filter_append_perm (fun r : Nat × Option ByteArray => pathTag r.1) rows.toList).length_eq
  simpa [normalized, observe_eq, ← Array.length_toList, Nat.add_comm] using h

theorem shortOfMany (rows : PathStrings) (hm : (paths rows).size > 1) (raw : ByteArray) (force : Bool) :
    (requested raw force rows).size < rows.size := by
  have h := normSize rows
  simp only [normalized, observe_eq, Array.size_append] at h
  unfold paths at hm
  simp only [requested, observe_eq, PathRoleValue.setPath, Array.size_append]
  split
  · change _ + 0 < _; omega
  · change _ + 1 < _; omega
