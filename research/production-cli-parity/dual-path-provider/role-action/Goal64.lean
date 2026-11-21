module
import all Patchelf.Elf.Basic
public import Patchelf.CLI.PathOccurrences
public import Patchelf.Elf.PathRoleRequest
public section
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Role64
def named (r : Nat × ByteArray) : Nat × Option ByteArray := (r.1,some r.2)
def completeNames (refs : PathStrings) : StringRefs := refs.map fun (k,n) => (k,n.getD .empty)
def ordered (v : PathRoleValue) : PathStrings := v.retained.map named ++ v.paths.map named

private theorem liftFilter (rows : StringRefs) (p : Nat → Bool) :
    (rows.map named).filter (fun r => p r.1) = (rows.filter fun r => p r.1).map named := by
  exact Array.filter_map

private theorem countedPresence (raw : ByteArray) :
    (!raw.data.contains 0 && (InterpSection.visible raw).isEmpty) = raw.isEmpty := by
  cases hn : raw.data.contains 0
  · have clean : StringTable.NoNullBytes raw := by
      intro i hi
      have mem : raw.data[i.val] ∈ raw.data := Array.getElem_mem ..
      rw [show raw.data[i.val] = 0 from hi] at mem
      rw [Array.contains_eq_true_of_mem mem] at hn; contradiction
    simp [InterpSection.visible,StringTable.findNullFrom_none_of_noNullBytes raw clean]
  · have ne : raw ≠ ByteArray.empty := by intro h; subst raw; have mem := Array.contains_iff_mem.mp hn; change (0 : UInt8) ∈ #[] at mem; exact Array.not_mem_empty _ mem
    simp [ByteArray.isEmpty,ne]

private theorem oneRole (rows : StringRefs) (raw : ByteArray) (tag : Nat)
    :
    ((rows.map named).filter (fun r => !pathTag r.1) ++
      (if !raw.data.contains 0 && (InterpSection.visible raw).isEmpty &&
          (MappedPathSet.paths (rows.map named)).isEmpty then #[]
       else #[(tag,some (InterpSection.visible raw))])) =
    ordered ((observePathRole rows).request (some (tag,raw)) []) := by
  rw [MappedPathSet.paths, liftFilter rows pathTag, liftFilter rows (fun k => !pathTag k)]
  have emp (xs : StringRefs) : (xs.map named).isEmpty = xs.isEmpty := by
    simp [Array.isEmpty]
  rw [emp,ordered,observe_eq]
  simp only [PathRoleValue.request,List.isEmpty_nil,if_true]
  rw [countedPresence]
  split <;> simp [named,InterpSection.visible]

/-- The actual registered ELF64 singleton-goal branch uses precisely the installed
request action on complete names, preserving page metadata and independent roles. -/
theorem singletonGoal (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool)
    (single : PathOccurrences.multiple s = false)
    (read : MappedPathSet.mapStrings (fun refs => (completeNames refs).map named) s.meaning = s.meaning) :
    PathOccurrences.goal src s raw force = .ok (MappedPathSet.mapStrings (fun refs =>
      ordered ((observePathRole (completeNames refs)).request (some (if force then 15 else 29,raw)) [])) s.meaning) := by
  simp only [PathOccurrences.goal,single,Bool.not_false,if_true]
  generalize h : s.meaning = m at *
  conv => lhs; rw [←read]
  have point := fun r => oneRole (completeNames r) raw (if force then 15 else 29)
  cases hn : raw.data.contains 0 <;>
    simp only [hn,Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false,
      Bool.true_and,Bool.false_and] at point ⊢ <;>
    simp only [MappedPathSet.someMeaning,MappedPathSet.setMeaning,MappedPathSet.mapStrings,
      Array.map_map,List.map_map,Function.comp_def,pure,Except.pure] <;>
    simp only [point]
end Role64
