import SlimPublication
import CacheModeUseful
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheFitImage.TwoMode
namespace SlimPublication
abbrev Effects (force : Bool) (src : ByteArray) (text dest file : String) (out : ByteArray) :=
  Publishes text dest file src out force ∧ validateBytes out = .ok () ∧ NoteResult src out ∧
    ∃ s, pathNameSource src = .ok (some s) ∧ MappedPathSet.check src s text.toUTF8 force out = .ok out

private theorem returned (h : (admitted force src text dest file).isOk=true) :
    ∃ p w, admitted force src text dest file=.ok p ∧ originalSet force src text dest file=.ok w ∧ w.val=emit src p.val := by
  cases eqn : admitted force src text dest file with
  | error why => rw [eqn] at h; cases h
  | ok p =>
    obtain ⟨w,done,bytes⟩ := p.property
    exact ⟨p,w,rfl,done,bytes⟩

theorem literal (h : (admitted force src text dest file).isOk=true) :
    ∃ out, Effects force src text dest file out := by
  obtain ⟨_,_,_,done,_⟩ := returned h
  exact literal_of_source (by rw [done]; rfl)

theorem literal_exact (h : (admitted force src text dest file).isOk=true) :
    ∃ p, admitted force src text dest file=.ok p ∧ Effects force src text dest file (emit src p.val) := by
  obtain ⟨p,w,got,_,bytes⟩ := returned h
  exact ⟨p,got,bytes ▸ w.property⟩
end SlimPublication
#print axioms SlimPublication.literal_exact
