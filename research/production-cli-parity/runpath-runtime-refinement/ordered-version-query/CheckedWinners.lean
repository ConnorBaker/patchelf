import OrderedQuery
namespace Patchelf.Research.OrderedQuery
open Patchelf.Elf ClassView MappedVersym VersionReference

private local instance : LawfulBEq ByteArray where
  rfl := by rintro ⟨a⟩; change (a == a) = true; simp
  eq_of_beq := by rintro ⟨a⟩ ⟨b⟩ h; change (a == b) = true at h; cases eq_of_beq h; rfl

deriving instance ReflBEq, LawfulBEq for Lookup, Request, Binding

theorem checked_inputs (h : MappedRequirements.check src dst pairs = .ok ()) :
    ∃ i, inputs src pairs = .ok i ∧ inputs dst [] = .ok i := by
  unfold MappedRequirements.check at h
  cases a : view src with
  | error e => simp [a,Bind.bind,Except.bind] at h
  | ok v =>
    cases b : view dst with
    | error e => simp [a,b,Bind.bind,Except.bind] at h
    | ok u =>
      cases c : MappedRequirements.roles v src <;> cases d : MappedRequirements.roles u dst <;>
        cases e : lookupRoles v src <;> cases f : lookupRoles u dst <;>
        simp [a,b,c,d,e,f,Bind.bind,Except.bind] at h
      rename_i rs rt vs vt
      by_cases routes : (vs.map Prod.fst == vt.map Prod.fst) = true
      · simp [need,routes,Pure.pure,Except.pure] at h
        cases g : MappedRequirements.bindings v src (vs.map Prod.snd) rs pairs <;>
          cases j : MappedRequirements.bindings u dst (vt.map Prod.snd) rt [] <;>
          simp [g,j] at h
        rename_i ms mt
        by_cases meanings : (ms == mt) = true
        · exact ⟨(vs.map Prod.fst,ms),by simp [inputs,a,c,e,g,Bind.bind,Except.bind,Pure.pure,Except.pure],
            by simp [inputs,b,d,f,j,Bind.bind,Except.bind,Pure.pure,Except.pure,eq_of_beq routes,eq_of_beq meanings]⟩
        · simp [meanings] at h
      · simp [need,routes] at h

theorem checked_winners (h : MappedRequirements.check src dst pairs = .ok ()) (name accept) :
    ∃ results, query src pairs name accept = .ok results ∧ query dst [] name accept = .ok results := by
  obtain ⟨i,a,b⟩ := checked_inputs h
  exact ⟨i.1.zipWith (fun r m => m.map (winner name accept r)) i.2,by simp [query,a,Functor.map,Except.map],by simp [query,b,Functor.map,Except.map]⟩

end Patchelf.Research.OrderedQuery
