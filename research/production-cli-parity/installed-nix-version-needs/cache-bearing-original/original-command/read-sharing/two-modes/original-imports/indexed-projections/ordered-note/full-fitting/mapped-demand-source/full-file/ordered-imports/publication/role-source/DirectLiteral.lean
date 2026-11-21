import SlimPublication
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheFitImage.TwoMode
namespace SlimPublication.Direct
abbrev Effects (force : Bool) (src : ByteArray) (text dest file : String) (out : ByteArray) :=
  Publishes text dest file src out force ∧ validateBytes out = .ok () ∧ NoteResult src out ∧
    ∃ s, pathNameSource src = .ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force out = .ok out

theorem literal_exact (h : (admitted force src text dest file).isOk=true) :
    ∃ p, admitted force src text dest file=.ok p ∧ Effects force src text dest file (emit src p.val) := by
  cases eqn : admitted force src text dest file with
  | error why => rw [eqn] at h; cases h
  | ok p =>
    obtain ⟨w,_,bytes⟩ := p.property
    exact ⟨p,rfl,bytes ▸ w.property⟩

theorem literal (h : (admitted force src text dest file).isOk=true) :
    ∃ out, Effects force src text dest file out := by
  obtain ⟨_,_,post⟩ := literal_exact h
  exact ⟨_,post⟩
end SlimPublication.Direct
#print axioms SlimPublication.Direct.literal_exact
