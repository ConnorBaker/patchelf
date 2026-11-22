import Patchelf.CLI.Flags
import SharedCheck
open Patchelf Elf ClassView MappedPathSet CLI
namespace StoredPolicy
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource policies normalize setMeaning retainChanged
  PathVersionNeeds.check PathOccurrences.checkCounted PathOccurrences.goal FileTrailer.split
  chooseSet ResolutionCache.cacheOwner pathProgramReads validateBytes

private theorem bindOK {x : Except String α} {f : α → Except String β} (h : (x >>= f) = .ok b) :
    ∃ a, x=.ok a ∧ f a=.ok b := by cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

theorem elected (h : checkElected src s t raw force body empty=.ok out) :
    (policies t==policies s)=true ∧ out=body := by
  unfold checkElected at h
  obtain ⟨_,_,h⟩ := bindOK h
  obtain ⟨_,_,h⟩ := bindOK h
  obtain ⟨_,policy,h⟩ := bindOK h
  obtain ⟨_,_,h⟩ := bindOK h
  obtain ⟨_,_,h⟩ := bindOK h
  exact ⟨by unfold need at policy; split at policy <;> simp_all, (Except.ok.inj h).symm⟩

private theorem unoption {x : Except ε α} (h : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

private theorem fresh (h : MappedPathSet.check src s raw force body=.ok out) :
    out=body ∧ ∃ t, pathNameSource body=.ok (some t) ∧ (policies t==policies s)=true := by
  unfold MappedPathSet.check at h
  obtain ⟨_,_,h⟩ := bindOK h
  obtain ⟨_ | t,seen,h⟩ := bindOK h
  · contradiction
  · exact ⟨(elected h).2,t,seen,(elected h).1⟩

private theorem sameOutput (h : PathOccurrences.check src s raw force body=.ok out) : out=body := by
  unfold PathOccurrences.check at h
  obtain ⟨_ | t,_,h⟩ := bindOK h
  · contradiction
  · dsimp only at h
    split at h <;> (repeat obtain ⟨_,_,h⟩ := bindOK h) <;> exact (Except.ok.inj h).symm

/-- Both exits of the actual stored-mode constructor imply fresh policy
equality. The changed exit independently elects the roles on the chosen body. -/
theorem equations (original : pathNameSource src=.ok (some s)) (h : storedMode? src raw e force=some out) :
    (out=src ∨ ((FileTrailer.split src e).body=src ∧ (validateBytes out).isOk=true)) ∧
    (∃ t, pathNameSource out=.ok (some t) ∧ (policies t==policies s)=true) ∧
    check src s raw force out=.ok out := by
  unfold storedMode? at h
  by_cases shape : (!raw.isEmpty && !raw.data.contains 0)=true
  · simp only [shape,guard,if_pos,original,Except.toOption,bind,Option.bind_some,pure,Pure.pure] at h
    cases first : MappedPathSet.check src s raw force src with
    | ok fixedValue =>
      simp only [first] at h
      have chosen : fixedValue=out := Option.some.inj h
      obtain rfl := chosen
      obtain rfl := (fresh first).1
      exact ⟨Or.inl rfl,⟨s,original,by simp⟩,first⟩
    | error why =>
      simp only [first] at h
      obtain ⟨_,whole,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨body,picked,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,valid,h⟩ := Option.bind_eq_some_iff.mp h
      cases result : PathOccurrences.check src s raw force body with
      | error why => rw [result] at h; contradiction
      | ok value =>
        rw [result] at h
        cases Option.some.inj h
        cases sameOutput result
        have ck := StoredCompact.chooseSet_checked (unoption picked)
        obtain ⟨_,seen⟩ := fresh ck
        exact ⟨Or.inr ⟨by split at whole <;> simp_all,by split at valid <;> simp_all⟩,seen,ck⟩
  · simp only [guard,shape,bind,Option.bind] at h
    contradiction
end StoredPolicy
