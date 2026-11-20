import CommonObserved
import PathSequenceRecords
namespace Patchelf.Elf.ClassView.StoredRunpath
open CommonPool

theorem original_both (s : Source v src text r ss i) (q : (qualifyingRecords s).isOk = true) :
    ∃ middle out refs, setClassPath src text false none page keepOld = .ok middle ∧
      observe src = .ok (refs,r.names) ∧ ReadsBoth src refs r.names ∧
      observe middle = .ok (refs.push (29,text),r.names) ∧ ReadsBoth middle (refs.push (29,text)) r.names ∧
      InsertPathEffect splitObserve src middle (29,text) ∧ retainRuntimeRelocations src middle = .ok () ∧
      removePreferred middle = .ok out ∧ observe out = .ok (refs,r.names) ∧ ReadsBoth out refs r.names ∧
      removePreferred out = .ok out := by
  obtain ⟨middle,out,refs,set,srcRead,midRead,effect,keep,remove,outRead,again⟩ :=
    original_records (page:=page) (keepOld:=keepOld) s q
  exact ⟨middle,out,refs,set,srcRead,observed srcRead,midRead,observed midRead,effect,keep,remove,
    outRead,observed outRead,again⟩
#print axioms original_both
end Patchelf.Elf.ClassView.StoredRunpath
