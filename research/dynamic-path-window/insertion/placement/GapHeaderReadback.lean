import GapInsertionSuccess
import ProgramTableMeaning
import SourceProgramReadback
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction

theorem runtimeHeader_of_bytes (before : DirectBoundary.Boundary source)
    (sameSize : target.size = source.size) (fits : 64 ≤ source.size)
    (same : ∀ i : Fin 64, target.byte i.val = source.byte i.val) :
    runtimeHeader target = .ok (before.image.order,before.image.header) := by
  have formatEq := format_of_prefix source target (by omega) (by omega)
    (fun i => same ⟨i.val,by have := i.isLt; omega⟩)
  have headerEq (order : ByteOrder) :
      ((readHeader ⟨.elf64,order⟩).run target).value =
        ((readHeader ⟨.elf64,order⟩).run source).value := by
    have left : (⟨0⟩ : Span (rowSize (header .elf64))).Fits target := by change 0+64 ≤ target.size; omega
    have right : (⟨0⟩ : Span (rowSize (header .elf64))).Fits source := by change 0+64 ≤ source.size; omega
    simp only [readHeader,Schema.readRow,GrowRead.value_bind]
    simp only [GrowRead.readSpan,left,right,↓reduceIte,Bind.bind,Except.bind,
      GrowRead.value_pure_instance,Nat.zero_add]
    apply congrArg Except.ok
    apply congrArg (headerValuesEquiv .elf64)
    apply congrArg (Schema.interpret order (header .elf64))
    exact funext (fun i => same ⟨i.val,i.isLt⟩)
  have old := (source_row_stages before).1
  unfold runtimeHeader at old ⊢
  rw [formatEq]
  cases fmt : (readFormat.run source).value with
  | error error => simpa only [fmt,Bind.bind,Except.bind] using old
  | ok format =>
    simpa only [fmt,Bind.bind,Except.bind,headerEq format.order,sameSize] using old

/-- Only the first eight schema bytes control the actual kind/flags selectors. -/
theorem program_kind_flags (left right : Fin 56 → UInt8)
    (same : ∀ i : Fin 8, left ⟨i.val,by have := i.isLt; omega⟩ = right ⟨i.val,by have := i.isLt; omega⟩) :
    (programInterpret ⟨.elf64,order⟩ left).kind = (programInterpret ⟨.elf64,order⟩ right).kind ∧
    (programInterpret ⟨.elf64,order⟩ left).flags = (programInterpret ⟨.elf64,order⟩ right).flags := by
  constructor
  · change scalar order 4 (fun i => left ⟨i.val,by have := i.isLt; omega⟩) =
      scalar order 4 (fun i => right ⟨i.val,by have := i.isLt; omega⟩)
    congr 1
    funext i
    exact same ⟨i.val,by have := i.isLt; omega⟩
  · change scalar order 4 (fun i => left ⟨4+i.val,by have := i.isLt; omega⟩) =
      scalar order 4 (fun i => right ⟨4+i.val,by have := i.isLt; omega⟩)
    congr 1
    funext i
    exact same ⟨4+i.val,by have := i.isLt; omega⟩

open Std.WP Lean.Order
set_option experimental.vcgen true

theorem source_header_fits (before : DirectBoundary.Boundary source) : 64 ≤ source.size := by
  have stage : Triple (runtimeHeader source) True (fun _ => 64 ≤ source.size) (fun _ => True) := by
    vcgen [runtimeHeader]
    by_contra! short
    have bad : ¬(⟨0⟩ : Span (rowSize (header .elf64))).Fits source := by change ¬(0+64 ≤ source.size); omega
    rename_i observed _ _
    simp only [readHeader,Schema.readRow,GrowRead.value_bind] at observed
    simp [GrowRead.readSpan,bad,Bind.bind,Except.bind] at observed
  exact stage.post_of_ok trivial (source_row_stages before).1

/-- The actual ELF/PHT readers depend on the fixed ELF header and the first
eight bytes of each row to select ordered program kinds and permissions. -/
theorem selectors_of_header (before : DirectBoundary.Boundary source)
    (headerRead : runtimeHeader target = .ok (before.image.order,before.image.header))
    (selectors : ∀ i ∈ List.range before.image.header.phnum.val, ∀ j : Fin 8,
      target.byte (before.image.header.phoff.val+i*56+j.val) =
        source.byte (before.image.header.phoff.val+i*56+j.val)) :
    ∃ rows, runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok rows ∧
      rows.map (fun p => (p.kind,p.flags)) = before.image.programs.map (fun p => (p.kind,p.flags)) := by
  let rows := (List.range before.image.header.phnum.val).map fun i =>
    ProgramTableMeaning.row target before.image.order (before.image.header.phoff.val+i*56)
  refine ⟨rows,headerRead,ProgramTableMeaning.runtime_table headerRead,?_⟩
  have sourceRows := Except.ok.inj (before.programsRead.symm.trans
    (ProgramTableMeaning.runtime_table (source_row_stages before).1))
  rw [sourceRows]
  simp only [rows,List.map_map]
  apply List.map_congr_left
  intro i hi
  apply Prod.ext
  all_goals
    have pair := program_kind_flags
      (fun j => target.byte (before.image.header.phoff.val+i*56+j.val))
      (fun j => source.byte (before.image.header.phoff.val+i*56+j.val))
      (order := before.image.order) (fun j => by
        change target.byte (before.image.header.phoff.val+i*56+j.val) =
          source.byte (before.image.header.phoff.val+i*56+j.val)
        exact selectors i hi j)
    first | exact pair.1 | exact pair.2


/-- Construction and the actual selectors, from source-side physical compatibility.
The metadata extent is a source mapping, not a proposed target table. -/
theorem construct_header_selectors
    (conditions : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym)
    (metadata : Extent source before.image.programs) (origin : metadata.offset = 0)
    (headerCovered : 64 ≤ metadata.size)
    (tableCovered : before.image.header.phoff.val+before.image.header.phnum.val*56 ≤ metadata.size) :
    let fields := patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
      (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
      (rw.offset.val-requestedDynamicSize before mode path) (rw.address.val-requestedDynamicSize before mode path)
      (requestedDynamicSize before mode path)
    scalarCompatible source before.image.order fields 0 64 = true →
    (List.range before.image.header.phnum.val).all (fun i =>
      scalarCompatible source before.image.order fields (before.image.header.phoff.val+i*56) 8) = true →
    ∃ target rows, construct source before mode path = .ok target ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok rows ∧
      rows.map (fun p => (p.kind,p.flags)) = before.image.programs.map (fun p => (p.kind,p.flags)) := by
  intro fields headerCompatible tableCompatible
  obtain ⟨target,built,sizeEq,frame⟩ := construct_payload conditions
  let observed := fun point => point < 64 ∨ ∃ i ∈ List.range before.image.header.phnum.val,
    before.image.header.phoff.val+i*56 ≤ point ∧ point < before.image.header.phoff.val+i*56+8
  obtain ⟨selected,selectedEq,offsetEq⟩ := TLSMapping.extent_selected metadata
  have selectedMem : selected ∈ before.image.programs.filter
      (SharedLoadGeometry.candidate metadata.address metadata.size) := by rw [selectedEq]; simp
  obtain ⟨member,selectedFacts⟩ := List.mem_filter.mp selectedMem
  simp only [SharedLoadGeometry.candidate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at selectedFacts
  have spanFits := metadata.fits
  rw [origin] at spanFits offsetEq
  have coverage (point : Nat) (elected : observed point) :
      ∃ p ∈ before.image.programs, p.offset.val ≤ point ∧ point < p.offset.val+p.fileSize.val := by
    have below : point < metadata.size := by
      rcases elected with elected | ⟨i,hi,lo,up⟩
      · omega
      · have := List.mem_range.mp hi
        omega
    exact ⟨selected,member,by omega,by omega⟩
  have agreement : ∀ pair ∈ fields, ∀ j : Fin 8, observed (pair.1+j.val) →
      (scalar64 before.image.order).symm (UInt64.ofNat pair.2) j = source.byte (pair.1+j.val) := by
    intro pair member j elected
    rcases elected with elected | ⟨i,hi,lo,up⟩
    · have checked := List.all_eq_true.mp (List.all_eq_true.mp headerCompatible pair member) j (List.mem_finRange j)
      simpa [show 0 ≤ pair.1+j.val ∧ pair.1+j.val < 0+64 from ⟨by omega,elected⟩] using checked
    · have check := List.all_eq_true.mp tableCompatible i hi
      have checked := List.all_eq_true.mp (List.all_eq_true.mp check pair member) j (List.mem_finRange j)
      simpa [show before.image.header.phoff.val+i*56 ≤ pair.1+j.val ∧
        pair.1+j.val < before.image.header.phoff.val+i*56+8 from ⟨lo,up⟩] using checked
  have preserved (point : Nat) (old : point < source.size) (elected : observed point) :
      target.byte point = source.byte point := frame observed coverage agreement point old elected
  obtain ⟨rows,read⟩ := selectors_of_header before
    (runtimeHeader_of_bytes before sizeEq (source_header_fits before)
      (fun i => preserved i.val (by have := i.isLt; omega) (Or.inl i.isLt)))
    (fun i hi j => preserved _ (by have := List.mem_range.mp hi; have := j.isLt; omega)
      (Or.inr ⟨i,hi,by omega,by have := j.isLt; omega⟩))
  exact ⟨target,rows,built,read⟩

end ElfDenotation.GapInsertion
