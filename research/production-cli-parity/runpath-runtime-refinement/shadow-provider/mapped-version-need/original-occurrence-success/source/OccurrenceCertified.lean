import OriginalLinked
import OriginalObservations
import OccurrenceProof
import NoteByUse
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement
namespace VersionWord.Joint

structure Realization (src : ByteArray) (pairs : List Names) where
  words : Words
  run : replaceStoredOccurrences src pairs = .ok (emit src words)
  linked : Effect src (emit src words) pairs
  observations : Observations src words pairs
  operands : retainForeignOperands src (emit src words) = .ok ()
  notes : ∃ ns, roleNotes src = .ok ns ∧ roleNotes (emit src words) = .ok ns

/-- Qualify an original file and its simultaneous replacement only.
    The destination occurs in the returned proofs and the sparse emitter. -/
def certify (src : ByteArray) (pairs : List Names) : Except String (Realization src pairs) := do
  let ⟨m,ps,planned⟩ ← NeededReplacement.capture src pairs
  let ws := PathIndex.words m.format ps
  let ⟨effect⟩ ← linkedEffect src ws pairs
  let roles ← observeWords src ws pairs
  let ⟨ns,oldNotes,newNotes⟩ ← NoteSelectors.checked src ws
  let ⟨v,hv⟩ ← marked (view src)
  if i386 : v.linuxI386 src = true then
    have keep : retainForeignOperands src (emit src ws) = .ok () := by
      by_cases same : (src == emit src ws) = true
      · simp [retainForeignOperands,same,pure,Except.pure]
      · simp [retainForeignOperands,same,hv,i386,roles.operands,oldNotes,newNotes,Bind.bind,Except.bind,pure,Except.pure]
    have run : replaceStoredOccurrences src pairs = .ok (emit src ws) := by
      obtain ⟨owners,aux,original,actual⟩ := effect
      have chk : checkObservation true (owners.map (action pairs),aux) (emit src ws) = .ok () := by
        simp [checkObservation,actual,Bind.bind,Except.bind,pure,Except.pure]
      simp [replaceStoredOccurrences,solves planned,original,chk,finishForeign,roles.names,keep,ws,Bind.bind,Except.bind,pure,Except.pure]
    return ⟨ws,run,effect,roles,keep,ns,oldNotes,RoleLaw.checked.mp newNotes⟩
  throw "joint occurrence realization requires i386"
end VersionWord.Joint
