import NamedSectionTable
import SharedPoolReadback
import SelectedSymbols
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation NamedSectionTable
open UsefulConstruction SharedDefinitionProbe

/-- Only st_value changes. st_name, st_info, st_other, st_shndx, size and name interpretation survive. -/
def edit (order : ByteOrder) (value : Option UInt64) (c : Cell) : Cell :=
  { c with rest := fun i => match value with
    | none => c.rest i
    | some v => if h : 4 ≤ i.val ∧ i.val < 12 then
        (scalar64 order).symm v ⟨i.val-4, by omega⟩ else c.rest i }

def edited (order : ByteOrder) (values : Nat → Option UInt64) (cells : List Cell) :=
  cells.zipIdx.map fun (c,i) => edit order (values i) c

theorem edited_read (src : Buffer) (writes : ProgramSchedule src.size) (order : ByteOrder)
    (oldPool oldSize newPool newSize offset count : Nat) (cells : List Cell) (values : Nat → Option UInt64)
    (old : readCells src order oldPool oldSize offset count = .ok cells)
    (rowsFit : offset+count*24 ≤ src.size) (poolFit : newPool+newSize ≤ src.size)
    (grows : oldSize ≤ newSize)
    (names : ∀ j : Fin oldSize, wordAt src writes (newPool+j.val) = src.byte (oldPool+j.val))
    (rows : ∀ i : Fin cells.length, ∀ j : Fin 24, wordAt src writes (offset+i.val*24+j.val) =
      (edit order (values i.val) cells[i.val]).raw order j) :
    readCells (writes.emit src) order newPool newSize offset count = .ok (edited order values cells) := by
  have len : count = cells.length := by simpa using (List.mapM_eq_ok_iff_forall₂.mp old).length_eq
  have sz : (writes.emit src).size = src.size := by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [edited,len],?_⟩
  intro i hi hj
  have valid : i < cells.length := by simpa [len] using hi
  let c := edit order (values i) cells[i]
  have facts := readCell_observed (SelectedSymbols.cell_observed old ⟨i,valid⟩)
  have fit : offset+i*24+24 ≤ (writes.emit src).size := by rw [sz]; omega
  have raw : ((GrowRead.readSpan (⟨offset+i*24⟩ : Span 24)).run (writes.emit src)).value = .ok (c.raw order) := by
    rw [GrowRead.readSpan_field _ _ fit]
    apply congrArg Except.ok
    funext j
    have bj : offset+i*24+j.val < (writes.emit src).size := by have := j.isLt; omega
    have same := (emit_wordAt src writes (offset+i*24+j.val)).trans (rows ⟨i,valid⟩ j)
    simpa only [Buffer.byte,dite_eq_left bj,Field.getBytes,Field.index,Span.field,c] using same
  have text := readText_shift src (writes.emit src) oldPool newPool oldSize newSize _ cells[i].text
    (VersionNeed.Reconstruction.readText_complete _ _ _ _ _ facts.2) grows (sz ▸ poolFit)
    (fun j => (emit_wordAt ..).trans (names j))
  simp only [List.get_eq_getElem,List.getElem_range,edited,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  change readCell _ _ _ _ _ = .ok c
  unfold readCell
  rw [raw]
  simp only [Bind.bind,Except.bind,c.raw_fields]
  change (do let t ← readText _ _ _ _; pure (Cell.mk c.nameIndex c.rest t)) = _
  rw [show readText (writes.emit src) newPool newSize c.nameIndex.toNat = .ok c.text from text]
  rfl
end ElfDenotation.TypedGapInsertion.StaticSites
