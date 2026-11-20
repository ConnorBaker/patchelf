import OccurrenceSource
import PriorityPublic
import Swap
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.ClassView.NeededRoleRows Patchelf.Research.NeededPublic
namespace VersionWord.Joint

def CommandEffect (src : ByteArray) := ∃ (before after : MappedRequirements.Source) (original : Observation)
    (out : ByteArray), MappedRequirements.elect src = .ok (some before) ∧ interpret src = .ok original ∧
    foreignReplaceWithSpelling src swap 4096 = .ok out ∧
    MappedRequirements.elect out = .ok (some after) ∧
    (MappedRequirements.applyRename swap (before.meaning []) == after.meaning []) = true ∧
    interpret out = .ok (original.1.map (action swap),original.2) ∧ retainForeignOperands src out = .ok () ∧
    ∀ w, Reached src w →
      _root_.main ["--replace-needed","libchoice.so","other.so","--replace-needed","other.so",
        "libchoice.so","--output","published.elf","input.elf"] w = command "published.elf" out w

def qualify (src : ByteArray) : Except String (PLift (CommandEffect src)) := do
  let o ← owner src
  let ⟨obs,h⟩ ← record (interpret src)
  let f ← realize src swap o obs h
  let prior ← cacheWinners src swap o
  let ⟨valid⟩ ← needProof (Licensed src f.words prior.spans ∧
    (src[4]? == some 1 || src[5]? == some 2) = true) "unsupported input class or cache footprint"
  let ⟨sp⟩ ← spelling
  match n : effectivePairs swap o.source.dependencies with
  | _::_::_ =>
    return ⟨by
      obtain ⟨out,chosen,checked,meaning,operands,finalCache⟩ := accepted o prior h n f.run valid.1 4096
      obtain ⟨after,target,equal⟩ := agrees_of_check checked
      rw [MappedRequirements.source_action] at equal
      exact ⟨o.source,after,obs,out,o.elected,h,chosen,target,equal,meaning,operands,
        fun w reached => literal_swap_output sp _ _ _ _ w reached valid.2 chosen prior.original finalCache operands f.nonMips⟩⟩
  | _ => throw "expected two effective original dependency names"

theorem source_public (source : (qualify src).isOk) : CommandEffect src := by
  cases h : qualify src with
  | error e => simp [h,Except.isOk,Except.toBool] at source
  | ok r => exact r.down

end VersionWord.Joint
#print axioms VersionWord.Joint.source_public
