import SelectedObservation
open Patchelf.Elf ClassView NameWalk
namespace CountedStored

private theorem invariant (xs : List α) (step : α → β → Except String (ForInStep β))
    (P : β → Prop) (h : ∀ a ∈ xs, ∀ b c, P b → step a b = .ok c →
      match c with | .done d | .yield d => P d) (start : P init)
    (ok : forIn xs init step = .ok result) : P result := by
  induction xs generalizing init with
  | nil => cases ok; exact start
  | cons a xs ih =>
    simp only [List.forIn_cons] at ok
    cases hs : step a init with
    | error e => simp [hs,bind,Except.bind] at ok
    | ok value =>
      have held := h a (by simp) init value start hs
      cases value with
      | done b => cases (by simpa [hs,bind,Except.bind,pure,Except.pure] using ok : b = result); exact held
      | yield b => exact ih (fun x hx => h x (by simp [hx])) held (by simpa [hs,bind,Except.bind] using ok)

def linkedStored (raw : ByteArray) (r : PathNameRole) :=
  r.rows.all fun (tag,i) => !pathTag tag || r.pool.extract i (i+raw.size+1) == raw.push 0

theorem fromSections (fixed : Fixed v f dst worlds) (read : pathNameSource dst = .ok (some b))
    (sections : ∀ sec ∈ v.sections, sec.kind = 6 → ∀ p, v.sections[sec.link]? = some p →
      ∀ rs, f.rows dst ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok rs →
        (rs.all fun (tag,i) => !pathTag tag || (p.file.bytes dst).extract i (i+raw.size+1) == raw.push 0) = true) :
    b.linked.all (linkedStored raw) = true := by
  have active := fixed.activeFile
  unfold NameWalk.active at active
  simp only [pathNameSource,fixed.format,pure,Except.pure,bind,Except.bind,active,Bool.false_eq_true,
    ↓reduceIte,fixed.viewOK] at read
  split at read
  · contradiction
  · rename_i records steps
    have held : records.fst.all (linkedStored raw) = true := by
      rw [← Array.forIn_toList] at steps
      refine invariant _ _ (fun (r : MProd (Array PathNameRole) DeclaredSymbolNames) => r.fst.all (linkedStored raw) = true) ?_ (by simp) steps
      intro sec mem st next old one
      by_cases live : (sec.kind == 11 || sec.kind == 6) = true
      · simp only [live,if_true] at one
        split at one
        · rename_i pool poolRead
          split at one
          · contradiction
          · rename_i unused guard
            by_cases sym : (sec.kind == 11) = true
            · simp only [sym,if_true] at one
              split at one <;> first | contradiction | cases one; exact old
            · simp only [sym,Bool.false_eq_true,↓reduceIte] at one
              split at one
              · contradiction
              · rename_i rows rowRead
                split at one
                · contradiction
                · cases one
                  have all := sections sec (by simpa using mem) (by simpa [sym] using live) pool poolRead rows rowRead
                  simpa only [Array.all_push,Bool.and_eq_true,linkedStored] using And.intro old all
        · contradiction
      · simp [live] at one
        cases one
        exact old
    split at read
    · simp only [fixed.worlds] at read
      split at read
      · contradiction
      · cases read; exact held
    · cases read; exact held
end CountedStored
