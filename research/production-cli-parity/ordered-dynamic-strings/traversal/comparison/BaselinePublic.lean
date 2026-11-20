import FrozenObservation
import FreshCommon
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

private theorem keptOnly (rows : List Row) (acc : Array (Nat × ByteArray))
    (zero : acc.toList.filter selectedPath = []) (absent : rows.any (fun (t,_) => t == 15 || t == 29) = false)
    (done_ : rows.foldlM (refStringStep pool) acc = .ok result) : result.toList.filter selectedPath = [] := by
  induction rows generalizing acc with
  | nil => simp [Pure.pure,Except.pure] at done_; subst result; exact zero
  | cons r rs ih =>
    obtain ⟨tag,i⟩ := r
    simp only [List.any_cons,Bool.or_eq_false_iff] at absent
    simp only [List.foldlM_cons] at done_
    by_cases h : tag == 1 || tag == 14 || tag == 15 || tag == 29
    · cases hname : (StringTable.mk pool).lookup i with
      | none => simp [refStringStep,h,hname,Bind.bind,Except.bind,Pure.pure,Except.pure] at done_
      | some name =>
        apply ih (acc.push (tag,name)) _ absent.2
        · simpa [refStringStep,h,hname,Bind.bind,Except.bind,Pure.pure,Except.pure] using done_
        · simp [selectedPath,pathTag,absent.1.1,absent.1.2] at *; exact zero
    · apply ih acc zero absent.2
      simpa [refStringStep,h,Bind.bind,Except.bind,Pure.pure,Except.pure] using done_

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
      rw [original_fold] at refs
      rw [List.foldlM_toArray] at refs
      exact keptOnly _ #[] (by simp) yes refs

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
