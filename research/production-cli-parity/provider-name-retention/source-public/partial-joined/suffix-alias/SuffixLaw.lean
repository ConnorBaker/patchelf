import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView
namespace ProviderSuffix

private theorem nonzeroUntil (p : ByteArray) (lo i : Nat) (start : lo ≤ i)
    (found : StringTable.findNullFrom p lo i = some name)
    (j : Nat) (atOrAfter : i ≤ j) (before : j < lo + name.size) :
    ∃ h : j < p.size, p[j]'h ≠ 0 := by
  rw [StringTable.findNullFrom.eq_def] at found
  split at found
  · rename_i fits
    split at found
    · cases found; rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_lt fits)] at before; omega
    · rename_i nz
      by_cases eq : i = j
      · subst j; exact ⟨fits,nz⟩
      · exact nonzeroUntil p lo (i+1) (by omega) found j (by omega) before
  · contradiction
termination_by p.size-i

/-- The suffix includes its original terminator when the relative index equals the visible length. -/
theorem lookupSuffix {pool : ByteArray} (path : (StringTable.mk pool).lookup i = some text)
    (offset : k ≤ text.size) :
    (StringTable.mk pool).lookup (i+k) = some (text.extract k text.size) := by
  obtain ⟨last,bytes⟩ := StringTable.lookup_window path
  obtain ⟨bound,zero⟩ := getElem?_eq_some_iff.mp last
  have initial : StringTable.findNullFrom pool i i = some text := by
    simpa [StringTable.lookup,show ¬ i ≥ pool.size by dsimp at bound; omega] using path
  have range := StringTable.findNullFrom_of_runway pool (i+k) (i+text.size) ⟨bound,zero⟩
    (fun j step stop => nonzeroUntil pool i i (by omega) initial j (by omega) stop)
    (i+k) (by omega) (by omega)
  have sliced := congrArg (fun s : ByteArray => s.extract k text.size) bytes
  dsimp only at sliced
  rw [ByteArray.extract_extract,Nat.min_self] at sliced
  simpa [StringTable.lookup,show ¬ i+k ≥ pool.size by dsimp at bound;omega,sliced] using range

/-- Any final pool(s) with equal content and fixed relative indices force the same visible suffix.
The wrapper is the one used for each enrolled row of providerRows. -/
theorem realizedRows {p q : ByteArray} (same : p=q)
    (requested : readRef p (29,i) = .ok (29,visible))
    (retained : readRef q (0x7fffffff,j) = .ok (0x7fffffff,old))
    (within : k ≤ visible.size) (different : visible.extract k visible.size ≠ old) :
    j ≠ i+k := by
  subst q; intro eq; subst j
  unfold readRef at requested retained
  split at requested <;> try contradiction
  rename_i text found
  cases requested
  have suf := lookupSuffix found within
  simp [suf,pure,Except.pure] at retained
  exact different retained
end ProviderSuffix
#print axioms ProviderSuffix.realizedRows
