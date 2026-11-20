import Patchelf.Elf.MappedRequirements
open Patchelf.Elf Patchelf.Elf.ClassView
namespace VersionWord

private instance : LawfulBEq ByteArray where
  rfl := by intro b; cases b with | mk arr => exact beq_self_eq_true arr
  eq_of_beq := by
    intro a b h
    cases a with | mk xs =>
      cases b with | mk ys =>
        exact congrArg ByteArray.mk (eq_of_beq (α := Array UInt8) h)

/-- Both interpretations reopen their own input. Filename substitution is
    simultaneous and preserves each requirement's complete auxiliary data. -/
def Meaning (src dst : ByteArray) (pairs : List StoredNeeded.Names) : Prop :=
  ∃ a b oldReq newReq oldSym newSym,
    view src = .ok a ∧ view dst = .ok b ∧
    MappedRequirements.roles a src = .ok oldReq ∧ MappedRequirements.roles b dst = .ok newReq ∧
    MappedVersym.roles a src = .ok oldSym ∧ MappedVersym.roles b dst = .ok newSym ∧
    MappedRequirements.meaning oldReq pairs = MappedRequirements.meaning newReq [] ∧
    oldSym.map (·.map MappedVersym.Table.meaning) = newSym.map (·.map MappedVersym.Table.meaning)

theorem checked_meaning (accepted : MappedRequirements.check src dst pairs = .ok ()) :
    Meaning src dst pairs := by
  unfold MappedRequirements.check at accepted
  cases sh : view src with | error _ => simp [sh,bind,Except.bind] at accepted | ok a =>
  cases th : view dst with | error _ => simp [sh,th,bind,Except.bind] at accepted | ok b =>
  cases sr : MappedRequirements.roles a src with | error _ => simp [sh,th,sr,bind,Except.bind] at accepted | ok old =>
  cases tr : MappedRequirements.roles b dst with | error _ => simp [sh,th,sr,tr,bind,Except.bind] at accepted | ok new =>
  cases ss : MappedVersym.roles a src with | error _ => simp [sh,th,sr,tr,ss,bind,Except.bind] at accepted | ok os =>
  cases ts : MappedVersym.roles b dst with | error _ => simp [sh,th,sr,tr,ss,ts,bind,Except.bind] at accepted | ok ns =>
  simp only [sh,th,sr,tr,ss,ts,Bind.bind,Except.bind] at accepted
  by_cases h : os.map (·.map MappedVersym.Table.meaning) = ns.map (·.map MappedVersym.Table.meaning)
  · by_cases k : MappedRequirements.meaning old pairs = MappedRequirements.meaning new []
    · exact ⟨a,b,old,new,os,ns,sh,th,sr,tr,ss,ts,k,h⟩
    · simp [need,h,k,pure,Except.pure] at accepted
  · simp [need,h] at accepted

end VersionWord
