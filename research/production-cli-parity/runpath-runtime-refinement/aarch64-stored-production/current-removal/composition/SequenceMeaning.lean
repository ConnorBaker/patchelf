import PreparedEffect
import Sequence

namespace Patchelf.Elf.ClassView.StoredRunpath

theorem source_meaning (s : Source v src text r ss i) (ready : Reversal src r ss i) :
    ∃ middle out refs, setClassPath src text false none page keepOld = .ok middle ∧
      observe src = .ok (refs,r.names) ∧ observe middle = .ok (refs.push (29,text),r.names) ∧
      removePreferred middle = .ok out ∧ observe out = .ok (refs,r.names) ∧
      removePreferred out = .ok out := by
  obtain ⟨middle,out,set,_,remove,_,restored,_,again⟩ := source_sequence (page := page) (keepOld := keepOld) s ready
  obtain ⟨same,refs,other,start,added⟩ := prepared_effect (page := page) (keepOld := keepOld) s
  have sameFile : same = middle := Except.ok.inj (other.symm.trans set)
  rw [sameFile] at added
  exact ⟨middle,out,refs,set,start,added,remove,restored.trans start,again⟩

end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.source_meaning
