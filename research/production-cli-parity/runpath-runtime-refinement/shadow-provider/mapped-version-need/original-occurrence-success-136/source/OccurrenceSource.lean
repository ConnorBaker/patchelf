import ProjectFile
import OccurrenceProof
import OriginalLinked
import NoteByUse
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

structure Fitted (src : ByteArray) (pairs : List Names) (s : MappedRequirements.Source)
    (original : Observation) where
  words : Words
  run : replaceStoredOccurrences src pairs s original = .ok (emit src words)
  linked : Effect src (emit src words) pairs
  observed : Joined src words s pairs
  operands : retainForeignOperands src (emit src words) = .ok ()

def realize (src : ByteArray) (pairs : List Names) (o : Owner src) (original : Observation)
    (initial : interpret src = .ok original) : Except String (Fitted src pairs o.source original) := do
  let ⟨m,ps,plan⟩ ← NeededReplacement.capture src pairs o.source
  let ws := PathIndex.words m.format ps
  let ⟨effect⟩ ← linkedEffect src ws pairs
  let a ← projectFile src ws pairs o
  let ⟨action⟩ ← needProof ((MappedRequirements.applyRename pairs (o.source.meaning []) == a.target.meaning []) = true)
    "projected object, dependency or GNU version meaning differs"
  let joined : Joined src ws o.source pairs := ⟨a.target,a.elected,action,a.retained⟩
  let ⟨ns,nold,nnew⟩ ← NoteSelectors.checked src ws
  let ⟨profile⟩ ← needProof (o.source.view.linuxI386 src = true) "expected i386 source"
  have operands : retainForeignOperands src (emit src ws) = .ok () := by
    by_cases same : (src == emit src ws) = true
    · simp [retainForeignOperands,same,pure,Except.pure]
    · simp [retainForeignOperands,same,o.header,profile,a.retained,nold,nnew,Bind.bind,Except.bind,pure,Except.pure]
  have run : replaceStoredOccurrences src pairs o.source original = .ok (emit src ws) := by
    obtain ⟨owners,aux,old,new⟩ := effect
    rw [old] at initial
    cases initial
    have chk : checkObservation true (owners.map (StoredNeeded.action pairs),aux) (emit src ws) = .ok () := by
      simp [checkObservation,new,Bind.bind,Except.bind,pure,Except.pure]
    simp [replaceStoredOccurrences,solves plan,chk,finishWith,joined.check,operands,ws,Bind.bind,Except.bind,pure,Except.pure]
  return ⟨ws,run,effect,joined,operands⟩
end VersionWord.Joint
#print axioms VersionWord.Joint.realize
