import Structural
import SequenceMeaning
import HeaderGeometry
namespace Patchelf.Elf.ClassView.StoredRunpath

theorem source_reversal (s : Source v src text r ss i) : Reversal src r ss i := by
  obtain ⟨eh,ph,sh,fit⟩ := header_geometry s.headerSource
  exact intrinsic_reversal s ⟨eh,ph,sh,fit⟩

theorem original_meaning (s : Source v src text r ss i) :
    ∃ middle out refs, setClassPath src text false none page keepOld = .ok middle ∧
      observe src = .ok (refs,r.names) ∧ observe middle = .ok (refs.push (29,text),r.names) ∧
      removePreferred middle = .ok out ∧ observe out = .ok (refs,r.names) ∧
      removePreferred out = .ok out :=
  source_meaning s (source_reversal s)

end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.original_meaning
