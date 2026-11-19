import GapInsertion
import GapProgramAction
import CheckedGapInsertion
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe GapInsertion

structure ProgramSchedule (size : Nat) where
  pht : List (Assignment size)
  suffix : List (Assignment size)

def ProgramSchedule.emit (source : Buffer) (writes : ProgramSchedule source.size) : Buffer :=
  eagerBuffer (writes.pht ++ writes.suffix) (fun i => source.byte i.val)

def scheduleWithReuse (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String (ProgramSchedule source.size) := do
  let p ← placement reuse source before mode path
  let _ ← p.fields.mapM fun (off,value) => do
    require (value < 2^64) "word overflow"
    require (off+8 ≤ source.size) "allocated row exceeds complete output extent"
  let fields ← (p.fields.drop 17).mapM fun (off,value) =>
    wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))
  let rows ← rowDemands source.size before.image.order (dynamic .elf64) p.dynamicOff p.dynamicRows
  let pool ← wireDemand source.size p.poolOff p.pool.size (fun i => p.pool[i.val])
  let typed ← GapProgramAction.rows p.rx.1 p.rw.1 p.relro.1 p.rx.2 p.rw.2 p.relro.2 p.dynamicIndex p.pool.size p.dynamicSize p.backing before.image.programs
  let pht ← rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
    (typed.map (programValuesEquiv .elf64).symm)
  return ⟨pht,fields ++ (rows ++ [pool])⟩

def constructWithReuse (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer :=
  ProgramSchedule.emit source <$> scheduleWithReuse reuse source before mode path


private def insert : CheckedGapInsertion.Insert := fun before mode path =>
  constructWithReuse true _ before mode path

abbrev step (before : DirectBoundary.Boundary src) := CheckedGapInsertion.stepWith insert before
abbrev realize := CheckedGapInsertion.realizeWith insert
abbrev roundTrip := CheckedGapInsertion.roundTripWith insert

end ElfDenotation.TypedGapInsertion
