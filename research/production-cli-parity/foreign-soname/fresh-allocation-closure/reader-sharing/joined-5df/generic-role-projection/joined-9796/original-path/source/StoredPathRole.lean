import Public
import PathScalarRecords

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

def qualifyingRecords (s : Source v src text r ss i) :=
  let p := makePlan src r ss
  Patchelf.Research.PathPublication.qualifyRelocations v src
    (PathIndex.words v.format [(p.site,i)] ++ p.fixed) s.viewSource

theorem source_records (s : Source v src text r ss i)
    (q : (qualifyingRecords s).isOk = true) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      InsertPathEffect splitObserve src out (29,text) ∧ retainRuntimeRelocations src out = .ok () := by
  obtain ⟨out,run,effect⟩ := source_common s (page := page) (keepOld := keepOld)
  cases h : qualifyingRecords s with
  | error why => simp [h,Except.isOk,Except.toBool] at q
  | ok yes =>
    have raw := (setClassPath_stored s.viewSource s.preparation s.allocation
      (page := page) (keepOld := keepOld)).1
    exact ⟨out,run,effect,Except.ok.inj (run.symm.trans raw) ▸ yes.down⟩

end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.source_records
