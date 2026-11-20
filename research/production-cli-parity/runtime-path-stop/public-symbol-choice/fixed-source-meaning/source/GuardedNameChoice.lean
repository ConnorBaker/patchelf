import NameWalkStrong
import Patchelf.CLI.Flags
namespace Patchelf.Elf.ClassView.RuntimePathStop
open Patchelf.CLI
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning

theorem elected_guard {src dst : ByteArray} {roles : PathNameSource}
    (original : pathNameSource src = .ok (some roles))
    (target : pathNameRoles dst = .ok (some roles.meaning.withoutPaths)) :
    checkRemoval src dst (some roles) = .ok () := by
  unfold checkRemoval
  simp only
  split
  · rename_i yes
    have eq : src = dst := eq_of_beq yes
    subst dst
    simp only [pathNameRoles,original,Functor.map,Except.map,Option.map_some,Except.ok.injEq,
      Option.some.injEq] at target
    exact if_pos (beq_iff_eq.mpr (congrArg some target))
  · rw [target]
    exact if_pos (by simp)

theorem checked_first {src dst : ByteArray} {roles : PathNameSource}
    (original : pathNameSource src = .ok (some roles))
    (preferred : remove src = .ok dst) (target : pathNameRoles dst = .ok (some roles.meaning.withoutPaths)) :
    (do chooseRemoval src (← pathNameSource src) (removeRuntimePaths src)) = .ok dst := by
  simp only [original,removeRuntimePaths,chooseRemoval,preferred,elected_guard original target,bind,Except.bind,
    pure,Except.pure]

theorem original_role {src : ByteArray} {m : PathNameMeaning} (read : pathNameRoles src = .ok (some m)) :
    ∃ roles, pathNameSource src = .ok (some roles) ∧ roles.meaning=m := by
  cases h : pathNameSource src with
  | error e => simp [pathNameRoles,h,Functor.map,Except.map] at read
  | ok roles =>
    cases roles with
    | none => simp [pathNameRoles,h,Functor.map,Except.map] at read
    | some r => exact ⟨r,rfl,by simpa [pathNameRoles,h,Functor.map,Except.map] using read⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.checked_first
