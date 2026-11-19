import SourceWire
import SharedLoadGeometry
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry

/-- A successful source mapping already proves virtual and file span bounds, at every
width including zero. The original DYNAMIC reader checked every LOAD before the mapping. -/
theorem source_mapped_bounds (before : DirectBoundary.Boundary source)
    (observed : mapped (segments before.image.programs) address width = .ok offset) :
    address+width ≤ 2^64 ∧ offset+width ≤ source.size := by
  have read := (source_row_stages before).2.1
  have valid : before.image.programs.all (fun p => p.kind.val != 1 ||
      (p.fileSize.val ≤ p.memorySize.val && p.offset.val+p.fileSize.val ≤ source.size &&
      p.address.val+p.memorySize.val ≤ 2^64)) = true := by
    by_contra bad
    simp only [readDynamic,require,ite_eq_right bad,Bind.bind,Except.bind] at read
    cases read
  rw [mapped_offsets,mappingOffsets] at observed
  cases old : before.image.programs.filter (candidate address width) with
  | nil => simp [old,uniqueOffset] at observed
  | cons row tl =>
    cases tl with
    | cons next rest => simp [old,uniqueOffset] at observed
    | nil =>
      have coord : row.offset.val+(address-row.address.val) = offset := by simpa [old,uniqueOffset] using observed
      have mem : row ∈ before.image.programs.filter (candidate address width) := by rw [old]; simp
      obtain ⟨member,hit⟩ := List.mem_filter.mp mem
      simp only [candidate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
      have bounds := List.all_eq_true.mp valid row member
      simp only [hit.1.1,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at bounds
      omega
end ElfDenotation.UsefulConstruction
