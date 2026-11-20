import PrioritySpelling

namespace VersionWord.Joint
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements NeededRoleRows

def OneKey (src old text : ByteArray) : Prop :=
  ∃ r original, elect src = .ok (some r) ∧ interpret src = .ok original ∧
  ∀ page, ∃ out, foreignReplaceWithSpelling src [(old,text)] page = .ok out ∧
    Accepts src out r [(old,text)] (original.1.map (action [(old,text)]), original.2)

def oneKey (src old text : ByteArray) : Except String (PLift (OneKey src old text)) := do
  let s ← qualifySpelling src old text
  let o := s.owner
  let pairs := [(old,text)]
  let ⟨obs,read⟩ ← record (interpret src)
  let ⟨lic⟩ ← needProof (Licensed src s.words []) "inconsistent physical demand"
  let ⟨effect⟩ ← nominalEffect src s.words pairs lic
  let ⟨n,originalNote,targetNote⟩ ← NoteSelectors.checked src s.words
  let ⟨((),spans),cache⟩ ← record ((noRuntimeCache src.size).run src)
  let ⟨conditions⟩ ← needProof (o.source.view.linuxI386 src = true ∧ roleNotesCacheFree n = true ∧
    effectivePairs pairs o.source.dependencies = [(old,text)] ∧
    effectivePairs pairs (o.source.dependencies ++ obs.1.flatMap (fun e => [e.2.1,e.2.2]) ++
      o.source.roles.flatMap (fun role => role.requirements.map (·.provider))) = [(old,text)])
    "unexpected dependency request or cache role"
  have ops : retainForeignOperands src (emit src s.words) = .ok () := by
    by_cases same : (src == emit src s.words) = true
    · simp [retainForeignOperands,same,pure,Except.pure]
    · simp [retainForeignOperands,same,o.header,conditions.1,s.retained,originalNote,targetNote,Bind.bind,Except.bind,pure,Except.pure]
  return ⟨o.source,obs,o.elected,read,fun page => by
    obtain ⟨oldValues,versions,original,target⟩ := effect
    rw [read] at original
    cases original
    exact choose_spelling (page:=page) o.elected read cache conditions.2.2.1 conditions.2.2.2 s.original s.generated
      ⟨s.checked,target,ops⟩ originalNote conditions.2.1⟩

end VersionWord.Joint
#print axioms VersionWord.Joint.oneKey
