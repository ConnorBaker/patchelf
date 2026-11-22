import Compact
import CheckedChoice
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

private theorem fixed (h : MappedPathSet.check src s raw force src=.ok out) : out=src := by
  unfold MappedPathSet.check at h
  obtain ⟨_,_,h⟩ := bindOK h
  obtain ⟨_ | t,_,h⟩ := bindOK h
  · contradiction
  · exact (elected h).2

theorem occurrence (h : PathOccurrences.check src s raw force body=.ok out) :
    out=body ∧ ∃ t, pathNameSource out=.ok (some t) ∧ (policies t==policies s)=true := by
  unfold PathOccurrences.check at h
  obtain ⟨_ | t,seen,h⟩ := bindOK h
  · contradiction
  · dsimp only at h
    split at h
    · obtain ⟨_,kept,h⟩ := bindOK h
      obtain ⟨_,_,h⟩ := bindOK h
      cases Except.ok.inj h
      exact ⟨rfl,t,seen,(elected kept).1⟩
    · obtain ⟨_,_,h⟩ := bindOK h
      obtain ⟨_,_,h⟩ := bindOK h
      obtain ⟨_,_,h⟩ := bindOK h
      obtain ⟨_,policy,h⟩ := bindOK h
      obtain ⟨_,_,h⟩ := bindOK h
      obtain ⟨_,_,h⟩ := bindOK h
      cases Except.ok.inj h
      exact ⟨rfl,t,seen,by unfold need at policy; split at policy <;> simp_all⟩

/-- Both exits of the actual stored-mode constructor imply fresh policy
equality. The changed exit independently elects the roles on the chosen body. -/
theorem selected (original : pathNameSource src=.ok (some s)) (h : StoredCompact.storedMode src raw e force=some out) :
    (out=src ∨ ((FileTrailer.split src e).body=src ∧ (validateBytes out).isOk=true)) ∧
    ∃ t, pathNameSource out=.ok (some t) ∧ (policies t==policies s)=true := by
  unfold StoredCompact.storedMode at h
  by_cases shape : (!raw.isEmpty && !raw.data.contains 0)=true
  · simp only [shape,guard,if_pos,original,Except.toOption,bind,Option.bind_some,pure,Pure.pure] at h
    rw [← StoredCompact.electedIdentity original] at h
    cases first : MappedPathSet.check src s raw force src with
    | ok fixedValue =>
      simp only [first] at h
      have chosen : fixedValue=out := Option.some.inj h
      obtain rfl := chosen
      obtain rfl := fixed first
      exact ⟨Or.inl rfl,s,original,by simp⟩
    | error why =>
      simp only [first] at h
      obtain ⟨_,whole,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      have plain : raw.data.contains 0 = false := by
        cases hn : raw.data.contains 0 <;> simp_all only [Bool.not_true, Bool.and_false, Bool.false_eq_true]
      have exit (op : Except String ByteArray) := StoredCompact.checked_exit (src := src) (s := s)
        (force := force) (op := op) plain
      simp only [guard,bind,Except.toOption,pure,Pure.pure] at exit
      rw [← exit] at h
      obtain ⟨body,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,valid,h⟩ := Option.bind_eq_some_iff.mp h
      cases result : PathOccurrences.check src s raw force body with
      | error why => rw [result] at h; contradiction
      | ok value =>
        rw [result] at h
        cases Option.some.inj h
        obtain ⟨rfl,seen⟩ := occurrence result
        exact ⟨Or.inr ⟨by split at whole <;> simp_all,by split at valid <;> simp_all⟩,seen⟩
  · simp only [guard,shape,bind,Option.bind] at h
    contradiction
end StoredPolicy
