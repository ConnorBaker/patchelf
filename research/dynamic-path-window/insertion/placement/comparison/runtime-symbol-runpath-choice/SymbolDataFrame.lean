import SelectedCellTextRetention
namespace ElfDenotation.LocalRoles.SymbolObservation
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeTrailingRemoval RuntimePoolText

/-- Same actual symbol row and its observed CString, including the first NUL.
    Equality may be established by disjointness or equal source origins. -/
theorem readCell_of_bytes (source target : Buffer) (order : ByteOrder)
    (pool size offset : Nat) (cell : Cell)
    (read : readCell source order pool size offset = .ok cell)
    (grows : source.size ≤ target.size) (poolFits : pool+size ≤ source.size)
    (rowBytes : ∀ i : Fin 24, target.byte (offset+i.val) = source.byte (offset+i.val))
    (nameBytes : ∀ i : Fin (cell.text.val.length+1),
      target.byte (pool+cell.nameIndex.toNat+i.val) = source.byte (pool+cell.nameIndex.toNat+i.val)) :
    readCell target order pool size offset = .ok cell := by
  obtain ⟨raw,text⟩ := readCell_observed read
  have valid : offset+24 ≤ source.size := by
    by_contra bad
    simp [GrowRead.readSpan,Span.Fits,bad] at raw
  have rawEq : (fun i : Fin 24 => target.byte (offset+i.val)) =
      (fun i : Fin 24 => source.byte (offset+i.val)) := funext rowBytes
  have newRaw : ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run target).value = .ok (cell.raw order) := by
    simpa only [GrowRead.readSpan,Span.Fits,show offset+24 ≤ target.size by omega,
      valid,ite_true,rawEq] using raw
  obtain ⟨_,_,inside,_,capacity⟩ := cstringAt_success source pool size cell.nameIndex.toNat cell.text.val text
  have named : RoleCore.readText target pool size cell.nameIndex.toNat = .ok cell.text :=
    text_complete target pool size cell.nameIndex.toNat cell.text
      (CStringLocalFrame.cstringAt_prefix_transport source target pool size cell.nameIndex.toNat
        pool size cell.nameIndex.toNat cell.text.val text inside capacity (by omega) nameBytes)
  unfold readCell
  rw [newRaw]
  simp only [Bind.bind,Except.bind]
  rw [cell.raw_fields,named]
  rfl

/-- Retain the ordered interpreted cells, not a projection that loses identity.
    No final selector or target-reader success occurs among the hypotheses. -/
theorem readCells_of_bytes (source target : Buffer) (order : ByteOrder)
    (pool size offset count : Nat) (cells : List Cell)
    (read : readCells source order pool size offset count = .ok cells)
    (grows : source.size ≤ target.size) (poolFits : pool+size ≤ source.size)
    (rowsSame : ∀ i < count, ∀ j : Fin 24,
      target.byte (offset+i*24+j.val) = source.byte (offset+i*24+j.val))
    (namesSame : ∀ cell ∈ cells, ∀ j : Fin (cell.text.val.length+1),
      target.byte (pool+cell.nameIndex.toNat+j.val) = source.byte (pool+cell.nameIndex.toNat+j.val)) :
    readCells target order pool size offset count = .ok cells := by
  apply List.mapM_eq_ok_iff_forall₂.mpr
  have old := List.mapM_eq_ok_iff_forall₂.mp read
  apply List.forall₂_iff_get.mpr
  refine ⟨old.length_eq,?_⟩
  intro i hi hj
  have one := old.get hi hj
  simp only [List.get_eq_getElem,List.getElem_range] at one ⊢
  exact readCell_of_bytes source target order pool size (offset+i*24) _ one grows poolFits
    (rowsSame i (by simpa using hi)) (namesSame _ (List.getElem_mem hj))
end ElfDenotation.LocalRoles.SymbolObservation
