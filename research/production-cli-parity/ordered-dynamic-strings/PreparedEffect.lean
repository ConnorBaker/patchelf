import FrozenObservation

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem prepared_effect (s : Source v src text r ss i) :
    ∃ out before, setClassPath src text false none page keepOld = .ok out ∧
      observe src = .ok (before,r.names) ∧ observe out = .ok (before.push (29,text),r.names) := by
  have readSource : read src = .ok (r,ss) := by
    simp [read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases refs : refStrings (r.head.pool.file.bytes src) r.rows.toArray with
  | ok before =>
    obtain ⟨out,run,observed⟩ := set_fresh_observe s refs (page := page) (keepOld := keepOld)
    exact ⟨out,before,run,by simp [observe,readSource,refs,Bind.bind,Except.bind,Pure.pure,Except.pure],observed⟩
  | error err =>
    have h := s.preparation
    cases test : need (v.format == r.head.v.format && !text.isEmpty && !text.data.contains 0 &&
      !r.rows.any (fun (t,_) => t == 15 || t == 29)) "expected an absent path" <;>
      simp only [prepare,readSource,Bind.bind,Except.bind,test,refs,reduceCtorEq] at h

end Patchelf.Elf.ClassView.StoredRunpath
