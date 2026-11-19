import SelectedSymbols
import SharedPoolReadback
namespace ElfDenotation.RetainedSymbolCells
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation UsefulConstruction

/-- Raw symbol rows are transported in full: st_shndx and every residual byte remain observed. -/
theorem readCell_transport
    (observed : readCell source order oldPool oldSize offset = .ok cell)
    (raw : ∀ bytes, ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run source).value = .ok bytes →
      ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run target).value = .ok bytes)
    (texts : ∀ index text, readText source oldPool oldSize index = .ok text →
      readText target newPool newSize index = .ok text) :
    readCell target order newPool newSize offset = .ok cell := by
  unfold readCell at observed ⊢
  cases r : ((GrowRead.readSpan (⟨offset⟩ : Span 24)).run source).value with
  | error e => simp [r,Bind.bind,Except.bind] at observed
  | ok bytes =>
    rw [raw bytes r]
    simp only [Bind.bind,Except.bind]
    cases t : readText source oldPool oldSize (rowEquiv order bytes).1.toNat with
    | error e => simp [r,t,Bind.bind,Except.bind] at observed
    | ok text =>
      rw [texts _ _ t]
      simpa only [r,t,Bind.bind,Except.bind,Pure.pure,Except.pure] using observed

/-- One actual ordered traversal; no name/index projection discards symbol identity. -/
theorem readCells_transport
    (observed : readCells source order oldPool oldSize offset count = .ok cells)
    (raw : ∀ i < count, ∀ bytes,
      ((GrowRead.readSpan (⟨offset+i*24⟩ : Span 24)).run source).value = .ok bytes →
      ((GrowRead.readSpan (⟨offset+i*24⟩ : Span 24)).run target).value = .ok bytes)
    (texts : ∀ index text, readText source oldPool oldSize index = .ok text →
      readText target newPool newSize index = .ok text) :
    readCells target order newPool newSize offset count = .ok cells := by
  apply List.mapM_eq_ok_iff_forall₂.mpr
  have relation := List.mapM_eq_ok_iff_forall₂.mp observed
  have bounded : List.Forall₂ (fun i cell => i < count ∧
      readCell source order oldPool oldSize (offset+i*24) = .ok cell) (List.range count) cells :=
    (List.forall₂_and_left _ _).mpr ⟨fun _ member => List.mem_range.mp member,relation⟩
  exact bounded.imp (fun i _ h => readCell_transport h.2 (raw i h.1) texts)

/-- A copied prefix retains every actual symbol CString, including suffix references and index zero. -/
theorem readCells_prefix
    (observed : readCells source order oldPool oldSize offset count = .ok cells)
    (raw : ∀ i < count, ∀ bytes,
      ((GrowRead.readSpan (⟨offset+i*24⟩ : Span 24)).run source).value = .ok bytes →
      ((GrowRead.readSpan (⟨offset+i*24⟩ : Span 24)).run target).value = .ok bytes)
    (grows : oldSize ≤ newSize) (fits : newPool+newSize ≤ target.size)
    (copied : ∀ i : Fin oldSize, target.byte (newPool+i.val) = source.byte (oldPool+i.val)) :
    readCells target order newPool newSize offset count = .ok cells := by
  exact readCells_transport observed raw (fun _ text read =>
    readText_shift source target oldPool newPool oldSize newSize _ text read grows fits copied)
end ElfDenotation.RetainedSymbolCells
