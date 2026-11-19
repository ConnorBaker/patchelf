import RuntimeGOTTransport
import StrippedRemoval
namespace ElfDenotation.StrippedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles.RoleCore

/-- A bounded optional runtime referent is retained by actual standalone removal.
Clearance concerns only its eight file bytes, not an assumed dynamic-root word. -/
theorem remove_present (before : DirectBoundary.Boundary src) (g : Resources before kept last)
    (selected : selector before.image.dynamic.rows 3 = .ok (some address))
    (noWrap : address+8 ≤ 2^64)
    (mapping : mapped (segments before.image.programs) address 8 = .ok offset)
    (fits : offset+8 ≤ src.size)
    (clear : Apart offset 8 (position before kept.length) 8) :
    ∃ dst, TrailingPathRemoval.construct src before = .ok dst ∧ dst.size=src.size ∧
      RuntimeGOT.observe dst = .ok ⟨before.image.order,before.image.header,before.image.programs,
        kept,some ⟨address,offset,(scalar before.image.order 8 (fun i => src.byte (offset+i.val))).val⟩⟩ := by
  obtain ⟨dst,built,sz,head,programs,dynamic,frame⟩ := runtime_rows before g
  have different : last.1.val ≠ 3 := by rcases g.path with h|h <;> omega
  have picked : selector kept 3 = .ok (some address) := by
    rw [g.rows,TrailingPathRemoval.selector_without_last kept last different] at selected
    exact selected
  refine ⟨dst,built,sz,RuntimeGOT.retained_present head programs dynamic picked noWrap mapping fits sz.ge ?_⟩
  intro i
  apply frame
  rcases clear with h|h
  · exact Or.inl (by have := i.isLt; omega)
  · exact Or.inr (by omega)

theorem remove_absent (before : DirectBoundary.Boundary src) (g : Resources before kept last)
    (selected : selector before.image.dynamic.rows 3 = .ok none) :
    ∃ dst, TrailingPathRemoval.construct src before = .ok dst ∧ dst.size=src.size ∧
      RuntimeGOT.observe dst = .ok ⟨before.image.order,before.image.header,before.image.programs,kept,none⟩ := by
  obtain ⟨dst,built,sz,head,programs,dynamic,frame⟩ := runtime_rows before g
  have different : last.1.val ≠ 3 := by rcases g.path with h|h <;> omega
  have picked : selector kept 3 = .ok none := by
    rw [g.rows,TrailingPathRemoval.selector_without_last kept last different] at selected
    exact selected
  exact ⟨dst,built,sz,RuntimeGOT.observe_absent head programs dynamic picked⟩
end ElfDenotation.StrippedRemoval
