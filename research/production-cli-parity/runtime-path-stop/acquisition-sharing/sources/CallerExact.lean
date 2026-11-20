module
public import Patchelf.CLI.Flags
public import CachedAdvance
public import OriginalAdvance
@[expose] public section
namespace Patchelf.CLI
open Patchelf.Elf
def priorChooseRemoval (src : ByteArray) (roles : Option ClassView.PathNameSource)
    (preferred : Except String ByteArray) : Except String ByteArray := do
  let check := fun out => do checkRemoval src out roles; return out
  match preferred >>= check with
  | .ok out => return out
  | .error reason =>
    let some source := roles | throw reason
    if let .ok out := ClassView.MappedPathStop.remove src source >>= check then return out
    if let .ok out := ClassView.priorAdvanceLeadingPath src >>= check then return out
    throw reason


theorem chooseRemoval_cached
    (acquired : ClassView.pathNameSource src = .ok (some source)) :
    chooseRemoval src (some source) preferred = priorChooseRemoval src (some source) preferred := by
  dsimp only [chooseRemoval,priorChooseRemoval]
  rw [ClassView.advanceLeadingPath_cached acquired,ClassView.original_advance_exact]
  rfl

theorem removal_acquired_exact (src : ByteArray) (preferred : Except String ByteArray) :
    (do let roles ← ClassView.pathNameSource src; chooseRemoval src roles preferred) =
    (do let roles ← ClassView.pathNameSource src; priorChooseRemoval src roles preferred) := by
  cases acquired : ClassView.pathNameSource src with
  | error why => rfl
  | ok roles =>
    cases roles with
    | none => rfl
    | some source => exact chooseRemoval_cached acquired

/-- Complete observations, including returned accessors and query traces. -/
def removalObservations (file : ByteArray) :=
  (Elf.parse file, ClassView.view file,
   (Elf.StoredNeeded.tables file.size).run file,
   ClassView.RuntimePathStop.read file, ClassView.pathNameSource file)

theorem removal_observations_exact (src : ByteArray) (preferred : Except String ByteArray) :
    (do let roles ← ClassView.pathNameSource src; chooseRemoval src roles preferred).map removalObservations =
    (do let roles ← ClassView.pathNameSource src; priorChooseRemoval src roles preferred).map removalObservations :=
  congrArg (fun result => result.map removalObservations) (removal_acquired_exact src preferred)
end Patchelf.CLI
