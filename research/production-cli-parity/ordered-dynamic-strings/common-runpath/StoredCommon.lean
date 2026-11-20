import FreshCommon
import PreparedEffect

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded
private theorem noPaths (s : Source v src text r ss i) : r.rows.any (fun (t,_) => t == 15 || t == 29) = false := by
  have input : read src = .ok (r,ss) := by
    simp [read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have h := s.preparation
  cases yes : r.rows.any (fun (t,_) => t == 15 || t == 29) with
  | false => rfl
  | true => simp [prepare,input,yes,need,Bind.bind,Except.bind] at h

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


theorem source_common (s : Source v src text r ss i) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      InsertPathEffect splitObserve src out (29,text) := by
  obtain ⟨out,before,ok,old,new⟩ := prepared_effect s (page := page) (keepOld := keepOld)
  have sourceRead : read src = .ok (r,ss) := by
    simp [read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ref : refStrings (r.head.pool.file.bytes src) r.rows.toArray = .ok before := by
    cases e : refStrings (r.head.pool.file.bytes src) r.rows.toArray <;>
      simp_all [observe,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [original_fold] at ref
  change r.rows.toArray.foldlM (refStringStep _) #[] = .ok before at ref
  rw [List.foldlM_toArray] at ref
  have hp := keptOnly _ #[] (by simp) (noPaths s) ref
  exact ⟨out,ok,fresh_common old hp new (Or.inl (Array.toList_push ..))⟩

end Patchelf.Elf.ClassView.StoredRunpath
