import PrioritySpelling
import ForeignCache

namespace VersionWord.Joint
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements NeededRoleRows

structure Selected (src old text : ByteArray) where
  role : Source
  nonMips : Patchelf.Research.NeededPublic.NonMips src
  obs : Observation
  elected : elect src = .ok (some role)
  original : interpret src = .ok obs
  fallback : ByteArray
  beforeCache : ∃ spans, (noRuntimeCache src.size).run src = .ok ((),spans)
  safeCache : ∃ spans, (noRuntimeCache fallback.size).run fallback = .ok ((),spans)
  other : originalSpelling src [(old,text)] role obs = .ok fallback
  realized : Accepts src fallback role [(old,text)] (obs.1.map (action [(old,text)]),obs.2)
  first : ∀ page, ∃ out, foreignReplaceWithSpelling src [(old,text)] page = .ok out ∧
    Accepts src out role [(old,text)] (obs.1.map (action [(old,text)]),obs.2)

def selectOne (src old text : ByteArray) : Except String (Selected src old text) := do
  let s ← qualifySpelling src old text
  let o := s.owner
  let pairs := [(old,text)]
  let ⟨obs,read⟩ ← record (interpret src)
  let ⟨lic⟩ ← needProof (Licensed src s.words []) "inconsistent physical demand"
  let ⟨effect⟩ ← nominalEffect src s.words pairs lic
  let ⟨n,originalNote,targetNote⟩ ← NoteSelectors.checked src s.words
  let ⟨spans,cache,after⟩ ← Patchelf.Research.NeededPublic.cacheEvidence src s.words
  let ⟨conditions⟩ ← needProof (o.source.view.linuxI386 src = true ∧ roleNotesCacheFree n = true ∧
    effectivePairs pairs o.source.dependencies = [(old,text)] ∧
    effectivePairs pairs (o.source.dependencies ++ obs.1.flatMap (fun e => [e.2.1,e.2.2]) ++
      o.source.roles.flatMap (fun role => role.requirements.map (·.provider))) = [(old,text)])
    "unexpected dependency request or cache role"
  have ops : retainForeignOperands src (emit src s.words) = .ok () := by
    by_cases same : (src == emit src s.words) = true
    · simp [retainForeignOperands,same,pure,Except.pure]
    · simp [retainForeignOperands,same,o.header,conditions.1,s.retained,originalNote,targetNote,Bind.bind,Except.bind,pure,Except.pure]
  have accepted : Accepts src (emit src s.words) o.source pairs (obs.1.map (action pairs),obs.2) := by
    obtain ⟨oldValues,versions,original,target⟩ := effect
    rw [read] at original
    cases original
    exact ⟨s.checked,target,ops⟩
  have spelling : originalSpelling src pairs o.source obs = .ok (emit src s.words) := by
    cases obs with | mk owners versions =>
     have check : checkObservation true (owners.map (action pairs),versions) (emit src s.words) = .ok () := by
      simp [checkObservation,accepted.2.1,Bind.bind,Except.bind,pure,Except.pure]
     have mat : spellingMaterials src old text o.source = .ok (s.words,s.reads) := s.original
     simp only [originalSpelling,conditions.2.2.2,mat,okBind,s.generated,check,accepted.1,ops,
      originalNote,conditions.2.1,need,if_true,pure,Except.pure]
  return ⟨o.source,s.nonMips,obs,o.elected,read,_,⟨_,cache⟩,⟨_,after⟩,spelling,accepted,fun page =>
    choose_spelling (page:=page) o.elected read cache conditions.2.2.1 conditions.2.2.2 s.original s.generated
      accepted originalNote conditions.2.1⟩

end VersionWord.Joint
#print axioms VersionWord.Joint.selectOne
