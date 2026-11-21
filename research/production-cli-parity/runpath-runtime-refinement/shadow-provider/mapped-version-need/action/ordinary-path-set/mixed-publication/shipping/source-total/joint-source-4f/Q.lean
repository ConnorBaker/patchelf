import ProjectChangedFile
import NominalSpellingEffect
import NoteByUse
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace MixedStorage
set_option linter.unusedSimpArgs false
private theorem realized (h : elect src = .ok (some s)) (w : mixedPathPlan src path names s = .ok ws)
    (dst : elect (emit src ws) = .ok (some t))
    (same : (s.objectData == t.objectData && rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) = true)
    (effect : Effect src (emit src ws) names)
    (role : RoleRequest src (emit src ws) (some (29,path)) names pathStringTag)
    (ops : retainForeignOperands src (emit src ws) = .ok ())
    (before : roleNotes src = .ok note) (free : roleNotesCacheFree note = true) :
    mixedPathSpelling src path names = .ok (emit src ws) := by
  obtain ⟨owners,vs,h1,h2⟩ := effect
  have nominal : checkObservation true (owners.map (action names),vs) (emit src ws) = .ok () := by
    simp [checkObservation,h2,bind,Except.bind,pure,Except.pure]
  simp only [mixedPathSpelling,h,w,dst,same,need,if_true,h1,nominal,role.checked,ops,before,free,
    bind,Except.bind,pure,Except.pure]
def qualify (src path : ByteArray) (names : List Names) : Except String { ws : Words //
    mixedPathSpelling src path names = .ok (emit src ws) ∧
    RoleRequest src (emit src ws) (some (29,path)) names pathStringTag } := do
  let o ← owner src
  let ⟨ws,plan⟩ ← record (mixedPathPlan src path names o.source)
  let ⟨valid⟩ ← needProof (Licensed src ws []) "inconsistent writes"
  let p ← whole src ws o valid
  let ⟨old,read⟩ ← record (do (← view src).stringRoles src pathStringTag)
  let ⟨action⟩ ← needProof (p.nine.map observePathRole =
    old.map (PathRoleValue.request (some (29,path)) names ∘ observePathRole)) "path or retained names differ"
  have requested : RoleRequest src (emit src ws) (some (29,path)) names pathStringTag :=
    ⟨old,p.nine,read,p.nineRead,action⟩
  let s := o.source
  let t := p.target
  let ⟨version⟩ ← needProof ((s.objectData == t.objectData &&
    rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) = true)
    "projected startup or binding differs"
  let ⟨effect⟩ ← nominalEffect src ws names valid
  let ⟨note,before,after⟩ ← NoteSelectors.checked src ws
  let ⟨safe⟩ ← needProof (roleNotesCacheFree note = true ∧ s.view.linuxI386 src = true) "unexpected source note role"
  have ops : retainForeignOperands src (emit src ws) = .ok () := by
    by_cases same : (src == emit src ws) = true
    · simp [retainForeignOperands,same,pure,Except.pure]
    · simp [retainForeignOperands,same,o.header,show o.source.view.linuxI386 src=true from safe.2,
        p.retained,before,after,bind,Except.bind,pure,Except.pure]
  return ⟨ws,realized o.elected plan p.elected version effect requested ops before safe.1,requested⟩
end MixedStorage
#print axioms MixedStorage.qualify
