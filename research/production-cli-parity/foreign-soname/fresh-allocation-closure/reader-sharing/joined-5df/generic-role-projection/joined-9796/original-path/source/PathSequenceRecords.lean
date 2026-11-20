import StoredPathRole
import OriginalMeaning

namespace Patchelf.Elf.ClassView.StoredRunpath

theorem original_records (s : Source v src text r ss i) (q : (qualifyingRecords s).isOk = true) :
    ∃ middle out refs, setClassPath src text false none page keepOld = .ok middle ∧
      observe src = .ok (refs,r.names) ∧ observe middle = .ok (refs.push (29,text),r.names) ∧
      InsertPathEffect splitObserve src middle (29,text) ∧ retainRuntimeRelocations src middle = .ok () ∧
      removePreferred middle = .ok out ∧ observe out = .ok (refs,r.names) ∧
      removePreferred out = .ok out := by
  obtain ⟨middle,out,refs,set,start,added,removed,restored,again⟩ := original_meaning (page:=page) (keepOld:=keepOld) s
  obtain ⟨same,run,effect,retained⟩ := source_records (page:=page) (keepOld:=keepOld) s q
  have sameFile := Except.ok.inj (run.symm.trans set)
  subst same
  exact ⟨middle,out,refs,set,start,added,effect,retained,removed,restored,again⟩

#print axioms original_records
end Patchelf.Elf.ClassView.StoredRunpath
