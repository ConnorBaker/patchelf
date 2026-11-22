module
public import Stored
public import Observed
@[expose] public section
open Patchelf Elf ClassView MappedPathSet CLI Certified
namespace CertifiedPolicy
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource accepted remaining validateBytes FileTrailer.split

private theorem passed {p : Prop} [Decidable p] (h : (guard p : Option Unit) = some u) : p := by
  by_cases truth : p
  · exact truth
  · simp [guard,truth] at h

theorem equations (original : pathNameSource src=.ok (some s)) (h : storedMode src raw e force=some out) :
    (out=src ∨ ((FileTrailer.split src e).body=src ∧ (validateBytes out).isOk=true)) ∧
    (∃ t, pathNameSource out=.ok (some t) ∧ (policies t==policies s)=true) ∧
    checked src s raw force out=.ok out := by
  unfold storedMode at h
  by_cases shape : (!raw.isEmpty && !raw.data.contains 0)=true
  · simp only [shape,guard,if_pos,original,Except.toOption,bind,Option.bind_some,pure,Pure.pure] at h
    cases first : accepted src s s raw force src with
    | ok u =>
      simp only [first,Except.isOk,Except.toBool,if_true] at h
      cases Option.some.inj h
      exact ⟨Or.inl rfl,⟨s,original,by simp⟩,read_checked ⟨src,s,original,first⟩⟩
    | error why =>
      simp only [first,Except.isOk,Except.toBool,Bool.false_eq_true,if_false] at h
      obtain ⟨_,whole,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨body,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,valid,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      obtain ⟨t,seen,ok⟩ := body.property
      exact ⟨Or.inr ⟨eq_of_beq (passed whole),passed valid⟩,
        ⟨t,seen,(rights ok).2⟩,read_checked body⟩
  · simp only [guard,shape,bind,Option.bind] at h
    contradiction

end CertifiedPolicy
