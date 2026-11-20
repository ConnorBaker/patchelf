module
import all Patchelf.Elf.StackPlacement

namespace Patchelf.Elf.ClassView

private def sameRole (p q : ProgramHeader) : Bool :=
  p.type == q.type && p.vaddr == q.vaddr && p.filesz == q.filesz && p.memsz == q.memsz

theorem client_at_ordinal {rows : Array ProgramHeader} {pos : Nat} {p q : ProgramHeader}
    (original : rows[pos]? = some q) (fields : sameRole p q = true) :
    findClient rows pos p = .ok q := by
  unfold findClient
  dsimp only
  rw [original]
  change (if sameRole p q then (Except.ok q : Except String ProgramHeader) else _) = _
  rw [if_pos fields]

theorem client_after_reorder {rows : Array ProgramHeader} {pos : Nat} {p q : ProgramHeader}
    (displaced : ∀ r, rows[pos]? = some r → sameRole p r = false)
    (unique : rows.filter (sameRole p) = #[q]) : findClient rows pos p = .ok q := by
  unfold findClient
  dsimp only
  unfold sameRole at unique
  cases atPos : rows[pos]? with
  | none =>
    rw [unique]
    rfl
  | some r =>
    have prior := displaced r atPos
    change (if sameRole p r then (Except.ok r : Except String ProgramHeader) else _) = _
    rw [if_neg (by simp [prior])]
    dsimp only [Bind.bind, Except.bind, Pure.pure]
    rw [unique]
    rfl

end Patchelf.Elf.ClassView
