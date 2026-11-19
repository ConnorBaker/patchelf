import SectionTableFrame
import ProgramTableMeaning
import SchemaWordAction
import ShrinkBytes
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore GapInsertion LocalRoles SectionVersions
open Schema

def resizeProgram (p : Program) (n : Nat) : Program :=
  {p with fileSize := (UInt64.ofNat n).toFin, memorySize := (UInt64.ofNat n).toFin}

def resizeSection (s : Section) (n : Nat) : Section :=
  (s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,(UInt64.ofNat n).toFin,s.2.2.2.2.2.2)

theorem two_program_fields (order : ByteOrder) (base n : Nat) (bytes : Nat → UInt8) :
    (programValuesEquiv .elf64) (atBytes order (program .elf64)
      (scalarPut order (base+40) n (scalarPut order (base+32) n bytes)) base) =
      resizeProgram ((programValuesEquiv .elf64) (atBytes order (program .elf64) bytes base)) n := by
  have file := at_scalarPut order ((program .elf64).take 5) .fileSize ((program .elf64).drop 6) bytes base n
  have mem := at_scalarPut order ((program .elf64).take 6) .memorySize ((program .elf64).drop 7)
    (scalarPut order (base+32) n bytes) base n
  change atBytes order (program .elf64) (scalarPut order (base+32) n bytes) base =
    setWordAfter ((program .elf64).take 5) .fileSize ((program .elf64).drop 6) _
      (atBytes order (program .elf64) bytes base) at file
  change atBytes order (program .elf64) (scalarPut order (base+40) n (scalarPut order (base+32) n bytes)) base =
    setWordAfter ((program .elf64).take 6) .memorySize ((program .elf64).drop 7) _
      (atBytes order (program .elf64) (scalarPut order (base+32) n bytes) base) at mem
  rw [mem,file]
  generalize atBytes order (program .elf64) bytes base = v
  rcases v with ⟨_,_,_,_,_,_,_,_,_⟩
  rfl

theorem one_section_field (order : ByteOrder) (base n : Nat) (bytes : Nat → UInt8) :
    atBytes order (sectionTable .elf64) (scalarPut order (base+32) n bytes) base =
      resizeSection (atBytes order (sectionTable .elf64) bytes base) n :=
  at_scalarPut order ((sectionTable .elf64).take 5) .fileSize ((sectionTable .elf64).drop 6) bytes base n

private theorem program_at (file : Buffer) (o : ByteOrder) (p : Nat) :
    ProgramTableMeaning.row file o p = (programValuesEquiv .elf64) (atBytes o (program .elf64) file.byte p) := by
  simp only [ProgramTableMeaning.row,programInterpret,Equiv.trans_apply,atBytes]

/-- Interpretation of the actual three scalar writes at their two declared records. -/
theorem changed_descriptors (before : DirectBoundary.Boundary src) (s : Source before index)
    :
    let p := before.image.header.phoff.val+index*56
    let h := before.image.header.shoff.val+before.image.layout.binding.index*64
    let base := before.image.layout.program.offset.val
    let n := before.image.layout.program.fileSize.val-16
    p+56 ≤ src.size → h+64 ≤ src.size → p+56 ≤ base → base+n ≤ h →
    ∃ target, construct src before = .ok target ∧ target.size = src.size ∧
      ProgramTableMeaning.row target before.image.order p = resizeProgram (ProgramTableMeaning.row src before.image.order p) n ∧
      SectionTableFrame.row target before.image.order h = resizeSection (SectionTableFrame.row src before.image.order h) n := by
  intro p h base n headFit sectionFit left right
  obtain ⟨target,built,sz,bytes⟩ := construct_bytes before s
  let o := before.image.order
  let initial := shiftedByte src base n
  let first := scalarPut o (p+32) n initial
  let second := scalarPut o (p+40) n first
  have atRow (decl : Schema) (q : Nat) (fit : q+rowSize decl ≤ src.size) :
      atBytes o decl target.byte q = atBytes o decl (scalarPut o (h+32) n second) q := by
    apply atBytes_congr
    intro j
    have bound : q+j.val < src.size := by have := j.isLt; omega
    exact bytes ⟨q+j.val,bound⟩
  have initialEq (decl : Schema) (q : Nat) (gap : q+rowSize decl ≤ base ∨ base+n ≤ q) :
      atBytes o decl initial q = atBytes o decl src.byte q := by
    apply atBytes_congr
    intro j
    have miss : ¬(base ≤ q+j.val ∧ q+j.val < base+n) := by have := j.isLt; omega
    exact ite_eq_right miss
  refine ⟨target,built,sz,?_,?_⟩
  · rw [program_at,program_at]
    rw [atRow _ _ headFit,atBytes_miss _ _ _ _ _ _ (Or.inl (by change p+56 ≤ h+32; omega))]
    rw [show second = scalarPut o (p+40) n (scalarPut o (p+32) n initial) from rfl,two_program_fields,
      initialEq _ _ (Or.inl left)]
  · change atBytes o (sectionTable .elf64) target.byte h = _
    rw [atRow _ _ sectionFit,one_section_field,show second = scalarPut o (p+40) n first from rfl,
      atBytes_miss _ _ _ _ _ _ (Or.inr (by omega)),show first = scalarPut o (p+32) n initial from rfl,
      atBytes_miss _ _ _ _ _ _ (Or.inr (by omega)),initialEq _ _ (Or.inr right)]
    rfl
end ElfDenotation.SameRootShrink
