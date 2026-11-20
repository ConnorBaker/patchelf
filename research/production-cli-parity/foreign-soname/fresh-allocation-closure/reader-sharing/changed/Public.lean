import FreshObservation
import FreshCommon
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

private theorem source_observed (s : Source v src text r ss i) :
    ∃ out before, setClassPath src text false none page keepOld = .ok out ∧
      observe src = .ok (before,r.names) ∧ observe out = .ok (before.push (29,text),r.names) ∧
      before.toList.filter selectedPath = [] := by
  have readSource : read src = .ok (r,ss) := by
    simp [read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have prep := s.preparation
  cases yes : r.rows.any (fun (t,_) => t == 15 || t == 29) with
  | true => simp [prepare,readSource,yes,need,Bind.bind,Except.bind] at prep
  | false =>
    cases refs : refStrings (r.head.pool.file.bytes src) r.rows.toArray with
    | error e =>
      cases gate : need (v.format == r.head.v.format && !text.isEmpty && !text.data.contains 0 &&
        !r.rows.any (fun (t,_) => t == 15 || t == 29)) "expected an absent path" <;>
        simp only [prepare,readSource,Bind.bind,Except.bind,gate,refs,reduceCtorEq] at prep
    | ok before =>
      obtain ⟨out,run,new⟩ := set_fresh_observe s refs (page := page) (keepOld := keepOld)
      refine ⟨out,before,run,by simp [observe,readSource,refs,Bind.bind,Except.bind,Pure.pure,Except.pure],new,?_⟩
      apply List.filter_eq_nil_iff.mpr
      intro row mem
      have tag := List.mem_map_of_mem (f := Prod.fst) mem
      rw [ref_tags refs] at tag
      obtain ⟨raw,hraw,hkey⟩ := List.mem_map.mp tag
      change ¬pathTag row.1 = true
      rw [← hkey]
      exact List.any_eq_false.mp yes raw (List.mem_filter.mp hraw).1

theorem prepared_effect (s : Source v src text r ss i) :
    ∃ out before, setClassPath src text false none page keepOld = .ok out ∧
      observe src = .ok (before,r.names) ∧ observe out = .ok (before.push (29,text),r.names) := by
  obtain ⟨out,b,ok,old,new,_⟩ := source_observed s (page := page) (keepOld := keepOld)
  exact ⟨out,b,ok,old,new⟩

theorem source_common (s : Source v src text r ss i) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧ InsertPathEffect splitObserve src out (29,text) := by
  obtain ⟨out,b,ok,old,new,absent⟩ := source_observed s (page := page) (keepOld := keepOld)
  exact ⟨out,ok,fresh_common old absent new (Or.inl (Array.toList_push ..))⟩
end Patchelf.Elf.ClassView.StoredRunpath
