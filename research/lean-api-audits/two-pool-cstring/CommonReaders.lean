import CommonPool
import Patchelf.Elf.StoredRunpathReader
namespace Patchelf.Elf.ClassView.CommonPool

private theorem array_success (f g : β → α → Except String β)
    (step : ∀ b a x, f b a = .ok x → g b a = .ok x)
    (items : Array α) (acc done : β) (seen : items.foldlM f acc = .ok done) :
    items.foldlM g acc = .ok done := by
  rw [←Array.foldlM_toList] at seen ⊢
  generalize items.toList = xs at seen ⊢
  induction xs generalizing acc with
  | nil => exact seen
  | cons a rest ih =>
    simp only [List.foldlM_cons] at seen ⊢
    cases m : f acc a with
    | error e => simp [m,bind,Except.bind] at seen
    | ok v => simpa [step acc a v m,bind,Except.bind] using ih v (by simpa [m,bind,Except.bind] using seen)

theorem names_extend {src pos small large f table xs} (bound : small ≤ large)
    (seen : StoredRunpath.names f table (strings src pos small).bytes = .ok xs) :
    StoredRunpath.names f table (strings src pos large).bytes = .ok xs := by
  simp only [StoredRunpath.names,Array.mapM_eq_foldlM] at seen ⊢
  apply array_success _ _ ?_ _ _ _ seen
  intro acc i x h
  let n := f.field table f.symbol (i*f.symbol.size) .name
  by_cases zero : (n == 0) = true
  · simp only [←show n = f.field table f.symbol (i*f.symbol.size) .name from rfl,zero,ite_true] at h ⊢; exact h
  · cases raw : (strings src pos small).lookup n with
    | none => simp [←show n = f.field table f.symbol (i*f.symbol.size) .name from rfl,zero,raw] at h; cases h
    | some text =>
      have same := extend bound raw
      simp [←show n = f.field table f.symbol (i*f.symbol.size) .name from rfl,zero,raw,same] at h ⊢; exact h

theorem refs_extend {src pos small large rows xs} (bound : small ≤ large)
    (seen : refStrings (strings src pos small).bytes rows = .ok xs) :
    refStrings (strings src pos large).bytes rows = .ok xs := by
  simp only [refStrings,Array.filterMapM] at seen ⊢
  apply array_success _ _ ?_ _ _ _ seen
  intro acc row x h
  by_cases tag : stringRefTag row.1 = true
  · cases raw : (strings src pos small).lookup row.2 with
    | none => simp [tag,readRef,raw,bind,Except.bind] at h; cases h
    | some text => simp [tag,readRef,raw,extend bound raw,bind,Except.bind] at h ⊢; exact h
  · simp [tag] at h ⊢; exact h
end Patchelf.Elf.ClassView.CommonPool
