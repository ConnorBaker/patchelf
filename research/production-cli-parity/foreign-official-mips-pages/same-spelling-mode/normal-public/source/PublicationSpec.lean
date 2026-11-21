import ModePublication
import PublicSource
open Patchelf Elf ClassView StoredNeeded CLI
namespace ModeCommand
set_option linter.unusedSimpArgs false

/-- Actual independent linked and mapped reads, with the publication request
and retained row ordering compared by the selected executable observer. -/
def Observations (src out text : ByteArray) (tag : Nat) : Prop :=
 ∃ v w before after old fresh,
  view src=.ok v ∧ view out=.ok w ∧
  v.dynamicStrings src=.ok before ∧ w.dynamicStrings out=.ok after ∧
  v.mipsRoles src false=.ok old ∧ w.mipsRoles out false=.ok fresh ∧
  (single text before && old.all (fun (_,rs) => rs.all (fun (_,rows) => single text rows)))=true ∧
  (after == setPathRefs tag none before && fresh == ModeVirtual.modeValues tag old)=true

attribute [local irreducible] view View.dynamicStrings View.mipsRoles

theorem publication_observations (h : mipsModePublication src out text tag=.ok ()) :
 Observations src out text tag := by
 unfold mipsModePublication at h
 cases a : view src with
 | error e => simp [a,bind,Except.bind] at h
 | ok v =>
 cases b : view out with
 | error e => simp [a,b,bind,Except.bind] at h
 | ok w =>
 cases c : v.dynamicStrings src with
 | error e => simp [a,b,c,bind,Except.bind] at h
 | ok before =>
 cases d : w.dynamicStrings out with
 | error e => simp [a,b,c,d,bind,Except.bind] at h
 | ok after =>
 cases e : v.mipsRoles src false with
 | error msg => simp [a,b,c,d,e,bind,Except.bind] at h
 | ok old =>
 cases f : w.mipsRoles out false with
 | error msg => simp [a,b,c,d,e,f,bind,Except.bind] at h
 | ok fresh =>
  refine ⟨v,w,before,after,old,fresh,a,b,c,d,e,f,?_⟩
  simp only [a,b,c,d,e,f,bind,Except.bind] at h
  let first := single text before && old.all (fun (_,rs) => rs.all (fun (_,rows) => single text rows))
  let second := after == setPathRefs tag none before && fresh == ModeVirtual.modeValues tag old
  change (do need first "expected one original MIPS path spelling"
             need second "published MIPS path mode differs")=.ok () at h
  by_cases hfirst : first=true
  · refine ⟨hfirst,?_⟩
    by_cases hsecond : second=true
    · exact hsecond
    · simp [need,hfirst,hsecond,bind,Except.bind,pure,Except.pure] at h
  · simp [need,hfirst,bind,Except.bind] at h
end ModeCommand
#print axioms ModeCommand.publication_observations
