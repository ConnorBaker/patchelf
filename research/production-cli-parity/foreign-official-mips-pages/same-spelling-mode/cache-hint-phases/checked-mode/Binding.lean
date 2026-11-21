import NamedMode
open Patchelf.Elf ClassView StoredNeeded
namespace CacheMode
theorem mode_output (s : ModeWitness.Source src text tag)
    (result : mipsPathMode s.v src text tag = .ok out) : out = emit src s.ws := by
  simp only [mipsPathMode, s.plan, Bind.bind, Except.bind, s.emitted, pure, Except.pure] at result
  repeat' split at result <;> try contradiction
  exact (Except.ok.inj result).symm

theorem source_frame (e : Evidence src text tag) (result : mipsPathMode e.mode.v src text tag = .ok out) :
    view out = .ok e.mode.v ∧ roleNotes out = roleNotes src ∧
    (do let v ← view out; named v out) = (do let v ← view src; named v src) := by
  rw [mode_output e.mode result]
  refine ⟨e.pages.freshView,e.opened.property.2.trans e.opened.property.1.symm,?_⟩
  simp only [e.pages.freshView,e.mode.seen,Bind.bind,Except.bind,e.namedNote.property.1,e.namedNote.property.2]
end CacheMode
#print axioms CacheMode.source_frame
