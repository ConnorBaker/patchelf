import SourceOne
import FitReady
import CacheArms
import ChooseFramed
namespace VersionWord.Joint
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements NeededRoleRows

def CoveredWorld (src old text : ByteArray) (page : Nat) : Prop :=
  OneKey src old text ∧ (∃span, (noRuntimeCache src.size).run src = .ok ((),span)) ∧
  ∃ r original, elect src = .ok (some r) ∧ interpret src = .ok original ∧
  ∃ out spans, foreignReplaceWithSpelling src [(old,text)] page = .ok out ∧
    (noRuntimeCache out.size).run out = .ok ((),spans) ∧ out.size = src.size ∧ ClassView.view out = ClassView.view src ∧ Accepts src out r [(old,text)] (original.1.map (action [(old,text)]), original.2)

def coveredWorld (src old text : ByteArray) (page : Nat) : Except String (PLift (CoveredWorld src old text page)) := do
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
  let p ← CacheProtected.captureProfile src
  let ⟨ar⟩ ← CacheProtected.arms p o.source pairs s.words
  let ⟨fit⟩ ← CacheProtected.fittedReady src old text p.spans page
  return ⟨by
    obtain ⟨oldValues,versions,original,target⟩ := effect
    rw [read] at original
    cases original
    have accepted : Accepts src (emit src s.words) o.source pairs (oldValues.map (action pairs),versions) :=
      ⟨s.checked,target,ops⟩
    have basic : OneKey src old text := ⟨o.source,_,o.elected,read,fun page =>
      choose_spelling (page:=page) o.elected read cache conditions.2.2.1 conditions.2.2.2
        s.original s.generated accepted originalNote conditions.2.1⟩
    refine ⟨basic,⟨_,cache⟩,o.source,_,o.elected,read,?_⟩
    obtain ⟨out,ran,fr⟩ := choose_framed (page:=page) (P:=CacheProtected.Frame p.spans src)
      o.elected read cache conditions.2.2.1 conditions.2.2.2 s.original s.generated accepted originalNote conditions.2.1
      (fun _ h => CacheProtected.nominal_frame ar h)
      (fun _ _ h => CacheProtected.fitting_frame ar.empty conditions.2.2.1 fit h)
      (fun _ h => ar.occurrence_finish h) ar.spelling
    obtain ⟨dst,comp,meaning⟩ := choose_spelling (page:=page) o.elected read cache conditions.2.2.1 conditions.2.2.2
      s.original s.generated accepted originalNote conditions.2.1
    cases Except.ok.inj (comp.symm.trans ran)
    exact ⟨_,p.cache,comp,p.absent fr,fr.size,(p.reselect fr).trans p.viewRead.symm,meaning⟩⟩
end VersionWord.Joint
#print axioms VersionWord.Joint.coveredWorld
