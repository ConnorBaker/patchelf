import RuntimePoolText
import SymbolCells
import Mathlib.Data.List.Forall2
namespace ElfDenotation.LocalRoles.SymbolObservation
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeTrailingRemoval RuntimePoolText
/-- Actual selected symbol-cell interpreter, retaining its numeric name index,
all twenty residual bytes, and the name including its first terminal NUL. -/
theorem readCell_preserved (source : Buffer) (order : ByteOrder)
    (pool size offset position : Nat) (fresh : RoleCore.Text)
    (fits : position+(fresh.val.length+1) ≤ source.size)
    (poolFits : pool+size ≤ source.size) (cell : Cell)
    (read : readCell source order pool size offset = .ok cell)
    (rowApart : Apart offset 24 position (fresh.val.length+1))
    (textApart : Apart (pool+cell.nameIndex.toNat) (cell.text.val.length+1)
      position (fresh.val.length+1)) :
    readCell (write source position fresh fits) order pool size offset = .ok cell := by
  obtain ⟨raw,text⟩ := readCell_observed read
  have valid : offset+24 ≤ source.size := by
    by_contra bad
    simp [GrowRead.readSpan,Span.Fits,bad] at raw
  have bytes : (fun i : Fin 24 => (write source position fresh fits).byte (offset+i.val)) =
      (fun i : Fin 24 => source.byte (offset+i.val)) := by
    funext i
    apply write_frame
    have := i.isLt
    rcases rowApart with left | right <;> omega
  have newRaw : ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run
      (write source position fresh fits)).value = .ok (cell.raw order) := by
    simpa only [GrowRead.readSpan,Span.Fits,write_size,valid,ite_true,bytes] using raw
  have named := text_complete source pool size cell.nameIndex.toNat cell.text text
  have newText := readText_preserved source pool size cell.nameIndex.toNat position
    cell.text fresh fits poolFits named textApart
  unfold readCell
  rw [newRaw]
  simp only [Bind.bind,Except.bind]
  rw [cell.raw_fields,newText]
  rfl

/-- Lift the SAME cell law through the existing ordered reader, retaining every
symbol occurrence and residual byte; names may be suffixes or nonzero empty. -/
theorem readCells_preserved (source : Buffer) (order : ByteOrder)
    (pool size offset count position : Nat) (fresh : RoleCore.Text)
    (fits : position+(fresh.val.length+1) ≤ source.size)
    (poolFits : pool+size ≤ source.size) (cells : List Cell)
    (read : readCells source order pool size offset count = .ok cells)
    (rowsApart : Apart offset (count*24) position (fresh.val.length+1))
    (textsApart : ∀ cell ∈ cells, Apart (pool+cell.nameIndex.toNat)
      (cell.text.val.length+1) position (fresh.val.length+1)) :
    readCells (write source position fresh fits) order pool size offset count = .ok cells := by
  apply List.mapM_eq_ok_iff_forall₂.mpr
  have old := List.mapM_eq_ok_iff_forall₂.mp read
  apply List.forall₂_iff_get.mpr
  refine ⟨old.length_eq,?_⟩
  intro i hi hj
  have one := old.get hi hj
  simp only [List.get_eq_getElem, List.getElem_range] at one ⊢
  apply readCell_preserved source order pool size (offset+i*24) position fresh fits poolFits
    _ one _ (textsApart _ (List.getElem_mem hj))
  have inside : i < count := by simpa using hi
  change offset+i*24+24 ≤ position ∨ position+(fresh.val.length+1) ≤ offset+i*24
  rcases rowsApart with left | right <;> omega
end ElfDenotation.LocalRoles.SymbolObservation
