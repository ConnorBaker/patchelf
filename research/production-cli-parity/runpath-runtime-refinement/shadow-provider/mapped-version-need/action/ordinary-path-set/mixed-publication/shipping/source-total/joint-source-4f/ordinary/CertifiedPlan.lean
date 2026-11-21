import ProjectChangedFile
import NominalSpellingEffect
import NoteByUse
import BindingTarget
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace MixedStorage
set_option linter.unusedSimpArgs false
private theorem certifiedResult (h : elect src = .ok (some s)) (w : mixedPathPlan src path names s = .ok ws)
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
structure Certificate (src path : ByteArray) (names : List Names) where
  ws : Words
  success : mixedPathSpelling src path names = .ok (emit src ws)
  nine : RoleRequest src (emit src ws) (some (29,path)) names pathStringTag
  four : RoleRequest src (emit src ws) (some (29,path)) names stringRefTag
  reloc : retainRuntimeRelocations src (emit src ws) = .ok ()
  ops : retainForeignOperands src (emit src ws) = .ok ()
  meaning : ∃ s t, elect src = .ok (some s) ∧ elect (emit src ws) = .ok (some t) ∧
    s.objectData = t.objectData ∧ (rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) = true

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def certify (src path : ByteArray) (names : List Names) : Except String (Certificate src path names) := do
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
  let ⟨four⟩ ← needProof (t.names.map observePathRole =
    s.names.map (PathRoleValue.request (some (29,path)) names ∘ observePathRole)) "published path action differs"
  have fourRead : RoleRequest src (emit src ws) (some (29,path)) names stringRefTag :=
    ⟨s.names,t.names,Mixed.names_of_elect o.elected,Mixed.names_of_elect p.elected,four⟩
  have eqs := Bool.and_eq_true_iff.mp version
  return ⟨ws,certifiedResult o.elected plan p.elected version effect requested ops before safe.1,requested,
    fourRead,p.retained,ops,s,t,o.elected,p.elected,eq_of_beq eqs.1,eqs.2⟩
end MixedStorage
#print axioms MixedStorage.certify
