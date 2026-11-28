import Batteries.Tactic.OpenPrivate
import Editor.Dynamic
import Editor.Window
open Editor Header Dynamic
open private Image Reference image imageAt VersionGoal VersionRule versionAccepts VersionChoice VersionChoice.mk VersionChoice.out
  checkedVersion VersionOrigin VersionOrigin.file VersionOrigin.zero VersionOrigin.fault versionOrigin from Editor.Dynamic

namespace VersionRetagSource
/-- Predict the actual version certificate on the original input and proposed writes. -/
theorem sufficient (src : ByteArray) (writes : Writes) (v fresh : Image) (refs : List Reference)
    (keep : List Area) (law : VersionRule src v refs before goal)
    (geometry : imageAt (View.schedule src writes) = .ok fresh)
    (covered : versionAccepts src (View.schedule src writes) fresh keep goal) :
    ∃ choice, checkedVersion src (emit src writes) v refs keep before goal law = .ok choice ∧
      VersionChoice.out choice = emit src writes := by
  have hg : image (emit src writes) = .ok fresh := by simpa only [View.schedule_eq] using geometry
  have hp : versionAccepts src (emit src writes) fresh keep goal := by simpa only [View.schedule_eq] using covered
  refine ⟨VersionChoice.mk _ fresh goal hg hp law,?_,rfl⟩
  simp only [checkedVersion,witness_ok hg,hp,dite_true,bind,Except.bind,pure,Except.pure]

private def cell (flags fileSize memSize address : Nat) (main : Bool) : Option (Option Nat) :=
  match versionOrigin #[⟨0,1,⟨0,fileSize⟩,0,memSize,flags,4096,0⟩] main 4096 address 4095 with
  | VersionOrigin.file p => some (some p)
  | VersionOrigin.zero => some none
  | VersionOrigin.fault => none

#guard cell 6 9 16 8 false == some (some 8) && cell 6 9 16 9 false == some none
#guard cell 6 9 16 9 true == some none && cell 4 9 16 9 true == some (some 9)
#guard cell 4 9 16 9 false == some none && cell 6 9 16 16 false == some (some 16)
#guard cell 6 9 16 16 true == some none && cell 4 9 16 4096 false == none
#guard cell 4 4096 4096 4095 false == some none && cell 0 9 16 1 false == none
end VersionRetagSource
