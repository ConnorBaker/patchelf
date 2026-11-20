import Patchelf.CLI.Flags

namespace Patchelf.Research.NeededPublic
open Elf
private abbrev Suc (x : Except String α) := ∃ a, x = .ok a
private theorem bSuc {m : Except String α} {k : α → Except String β} (h : Suc m) (t : ∀ x, Suc (k x)) :
    Suc (m >>= k) := by obtain ⟨a,rfl⟩ := h; exact t a
private theorem lSuc (xs : List α) (b : β) (f : α → β → Except String (ForInStep β))
    (body : ∀ x ∈ xs, ∀ a, Suc (f x a)) : Suc (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact ⟨b,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨v,h⟩ := body x (by simp) b
    rw [h]
    cases v with
    | done _ => exact ⟨_,rfl⟩
    | yield _ => exact ih _ (fun x h => body x (by simp [h]))

private theorem iteSuc {p : Prop} [Decidable p] (a b : Except String α)
    (h : p → Suc a) (k : ¬p → Suc b) : Suc (if p then a else b) := by split <;> solve_by_elim

private theorem pureSuc (a : α) : Suc (pure a) := ⟨_,rfl⟩

structure CacheRoom (src : ByteArray) (e : ElfFile) (i : Nat) (note : Section) : Prop where
  chosen : ResolutionCache.removalIndex src e = .ok (some i)
  positive : i ≠ 0
  names : e.header.shstrndx.toNat ≠ i
  selected : e.sections[i]? = some note
  noteFits : note.offset.val + note.encodedSize ≤ src.size
  programFits : e.header.phoff.val + e.phdrs.size*56 ≤ src.size
  sectionFits : e.header.shoff.val + e.sections.size*64 ≤ src.size
  simple : ∀ s ∈ e.sections, s.type.raw ≠ 17 ∧ s.type.raw ≠ 18
  symbols : ∀ s ∈ e.sections, s.type = Layout.ShType.SHT_SYMTAB ∨ s.type = Layout.ShType.SHT_DYNSYM →
    s.encodedSize % 24 = 0

theorem CacheRoom.drops (h : CacheRoom src e i note) :
    ∃ result, ResolutionCache.removeWithProgramMap src e = .ok result := by
  change Suc _
  unfold ResolutionCache.removeWithProgramMap
  have fits : (decide (note.offset.val + note.encodedSize > src.size) ||
      decide (e.header.phoff.val + e.phdrs.size*56 > src.size) ||
      decide (e.header.shoff.val + e.sections.size*64 > src.size)) = false := by
    simp [h.noteFits,h.programFits,h.sectionFits]
  rw [h.chosen]
  simp only [Except.bind, bind, h.selected, beq_eq_false_iff_ne.mpr h.positive,
    beq_eq_false_iff_ne.mpr h.names, fits, Bool.false_eq_true, if_false,
    ← Array.forIn_toList, Std.Legacy.Range.forIn_eq_forIn_range']
  apply bSuc
  · apply lSuc
    intro s hs _
    obtain ⟨g,x⟩ := h.simple s (by simpa using hs)
    simp [g,x,bne]
    exact ⟨_,rfl⟩
  intro _
  have good (s : Section) (hs : s ∈ e.sections.toList)
      (active : ¬ (s.type != Layout.ShType.SHT_SYMTAB && s.type != Layout.ShType.SHT_DYNSYM) = true) :
      (s.encodedSize % 24 != 0) = false := by
    have sym : s.type = Layout.ShType.SHT_SYMTAB ∨ s.type = Layout.ShType.SHT_DYNSYM := by
      by_cases eq : s.type = Layout.ShType.SHT_SYMTAB
      · exact Or.inl eq
      · exact Or.inr (by simpa [eq] using active)
    simp [h.symbols s (by simpa using hs) sym]
  repeat' first
    | exact pureSuc _
    | (apply bSuc)
    | (apply lSuc)
    | intro _
    | (apply iteSuc)
  all_goals rename_i sym belongs acc active bad
  all_goals rw [good sym belongs active] at bad
  all_goals contradiction

end Patchelf.Research.NeededPublic
