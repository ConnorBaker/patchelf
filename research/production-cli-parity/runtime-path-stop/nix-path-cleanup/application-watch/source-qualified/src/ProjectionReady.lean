import SelectedCheck

namespace Patchelf.Research.StoredObservation
open Elf Elf.ClassView StoredNeeded RuntimePathStop MappedPathSet

private theorem parts {a : Except String α} {f : α → Except String β} (ok : (a >>= f).isOk) :
    ∃ x, a = .ok x ∧ (f x).isOk := by
  cases a with
  | error e => contradiction
  | ok x => exact ⟨x,rfl,ok⟩

/-- The registered source projection already traverses the original header and numeric frames. -/
theorem projection_ready {h : pathNameSource src = .ok (some s)}
    (ok : (registered src s h ws count text force).isOk) :
    ∃ v, ∃ hv : view src = .ok v, (PathPublication.qualifyObserved v src ws hv (some count)).isOk := by
  unfold registered at ok
  obtain ⟨⟨_⟩,_,rest⟩ := parts ok
  obtain ⟨_,seen,_⟩ := parts rest
  have pass := congrArg Except.isOk seen
  unfold qualify at pass
  obtain ⟨⟨v,hv⟩,_,rest⟩ := parts pass
  obtain ⟨cert,seen,_⟩ := parts rest
  exact ⟨v,hv,by rw [seen]; rfl⟩
end Patchelf.Research.StoredObservation
