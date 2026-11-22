import CheckedMove
import CleanTrailer
import FinalVersions74
import ExactObjects
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.Requested

structure Result (src raw : ByteArray) where
  move : Moved.Result src raw
  target : PathNameSource
  seen : pathNameSource move.clean=.ok (some target)
  names : Equations move.before target raw
  check : MappedPathSet.check src move.before raw true move.clean = .ok move.clean
  command : ∃ pe, parse src=.ok pe ∧ CLI.moveOrdinaryPool src pe.elf raw=validation move.clean

def fromOriginal (src raw : ByteArray) : E (Result src raw) := do
  let r ← Moved.qualify src raw
  let ⟨t,seen⟩ ← r.reopen
  let ⟨n⟩ ← forecast r t
  let ⟨objects⟩ ← Moved.Objects.retainedAt r t seen
  let ⟨ver⟩ ← FinalVersion.retained r t
  let passed := (checked r seen n objects ver).2
  match old : parse src with
  | .error err => throw (ValidateFailure.parseFailed err).message
  | .ok pe =>
    let ⟨tail⟩ ← trailer r pe.elf
    return ⟨r,t,seen,n,passed,⟨pe,old,caller r old passed tail⟩⟩
end Moved.Requested
