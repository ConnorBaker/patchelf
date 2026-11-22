import FixedWindows

open Patchelf.Elf ClassView StoredNeeded ApplicationRead

namespace BootstrapPrefix

/-- The protected-prefix test on a candidate is exactly consistent, representable
    writes and complete retention of every enrolled physical read under those writes. -/
theorem checked_load (src : ByteArray) (f : Format) (base : Nat) (r : Slot → Nat)
    (start va delta : Nat) (keep : List Span) :
    ((loadWords f src.size base r start va delta).toOption.any
      (fun ws => decide (Licensed src ws keep))) = true ↔
    ∃ ws, loadWords f src.size base r start va delta = .ok ws ∧
      Licensed src ws [] ∧ Retains src (emit src ws) keep := by
  cases h : loadWords f src.size base r start va delta with
  | error e => simp [Except.toOption]
  | ok ws =>
    simp only [Except.toOption, Option.any_some, decide_eq_true_eq, Except.ok.injEq,
      exists_eq_left']
    constructor
    · intro l
      exact ⟨⟨l.1,by simp⟩,(licenses_iff l).1 l⟩
    · exact fun ⟨base, kept⟩ => (licenses_iff base).2 kept

end BootstrapPrefix
