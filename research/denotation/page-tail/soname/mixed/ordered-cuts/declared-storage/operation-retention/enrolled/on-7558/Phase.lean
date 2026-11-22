import Law
import Acquire
open Patchelf Elf ClassView CLI InitialLoadTail
namespace PublicAdd

theorem skipped (no : pathNameSource src = .ok none) :
    flagBytes (args name dest files) o src proposed = .ok proposed := by
  rw [atFlags]
  unfold checked demands
  split <;> simp only [no] <;> rfl

attribute [local irreducible] place view retain MappedPathSet.retainChanged acquire pathNameSource

theorem onRegistered (changed : (proposed != src) = true)
    (source : pathNameSource src = .ok (some s))
    (ok : flagBytes (args name dest files) o src proposed = .ok final) :
    ∃ opened main v, let ds : Demand := [(.glibcOpened,opened),(.linuxMain,main)]
      acquire s.view src = .ok ds ∧ place ds proposed = .ok final ∧ view final = .ok v ∧
      retain ds v final = .ok () ∧ MappedPathSet.retainChanged src final = .ok () ∧
      (ReadsAt s.view src .glibcOpened opened ∧ ReadsAt v final .glibcOpened opened) ∧
      (ReadsAt s.view src .linuxMain main ∧ ReadsAt v final .linuxMain main) := by
  rw [atFlags] at ok
  unfold checked demands at ok
  simp only [changed, if_true, source] at ok
  change ((acquire s.view src) >>= _) = _ at ok
  obtain ⟨ds,got,last⟩ := bindOK ok
  obtain ⟨opened,main,rfl,originalOpened,originalMain⟩ := acquired got
  obtain ⟨out,placed,last⟩ := bindOK last
  obtain ⟨v,fresh,last⟩ := bindOK last
  obtain ⟨u,retained,last⟩ := bindOK last
  obtain ⟨_,kept,endOk⟩ := bindOK last
  cases endOk
  exact ⟨opened,main,v,got,placed,fresh,retained,kept,⟨originalOpened,retainsWorld retained (by simp)⟩,
    ⟨originalMain,retainsWorld retained (by simp)⟩⟩
end PublicAdd
