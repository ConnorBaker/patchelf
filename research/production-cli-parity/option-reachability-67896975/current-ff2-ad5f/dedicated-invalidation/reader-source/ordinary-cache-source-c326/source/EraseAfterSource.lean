import BothGuards
import RetainedNoteSource
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
structure EraseSuccess (src : ByteArray) (names : List ByteArray) where
  cache : {p : CacheErasure // Licensed src p.words p.reads}
  dependency : NeededRemovalPlan src
  acquired : cacheErasure src=.ok cache
  planned : planNeededRemoval src names false=.ok dependency
  success : eraseDedicatedCacheAfter src (emit src dependency.words)=
    .ok (cache.val.output (emit src dependency.words))
  publication : ∀ a opts, CLI.publishedMipsRoles a opts src
    (cache.val.output (emit src dependency.words)) (some (keptDynamicStrings names false))=.ok ()
  absent : ∃ ss, (noRuntimeCache (cache.val.output (emit src dependency.words)).size).run
    (cache.val.output (emit src dependency.words))=.ok ((),ss)
  notes : retainedNotes (cache.val.output (emit src dependency.words))=retainedNotes src
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
/-- Original-only directory, NOTE, ownership and mapped-role resources establish
all guards of the actual dedicated erasure after the actual dependency plan.
Ordinary no-op scheduling is intentionally left to the calling operation. -/
def erasureSource (src : ByteArray) (names : List ByteArray) :
    Except String (EraseSuccess src names) := do
  let ⟨dep,planned⟩ ← marked (planNeededRemoval src names false)
  let ⟨p,acquired⟩ ← marked (cacheErasure src)
  let ⟨overwrite,licence⟩ ← overwriteResources src p dep.words
  let ws := p.val.words++dep.words
  let ⟨v,_⟩ ← marked (view src)
  let ⟨absence⟩ ← cacheFree src ws v
  let ⟨notesEqual⟩ ← retainedNoteResources src ws v
  let ⟨originalNotes,oldNotes⟩ ← marked (retainedNotes src)
  let ⟨roles⟩ ← retained src p.val dep.words names
  let ⟨publish⟩ ← publication src ws names
  return ⟨p,dep,acquired,planned,by
    obtain ⟨ss,absent⟩ := absence
    have schedule := scheduled p.val src dep.words
    have length : (p.val.output (emit src dep.words)).size=src.size := by
      rw [schedule]; exact emit_size
    have cacheFree : (noRuntimeCache (p.val.output (emit src dep.words)).size).run
        (p.val.output (emit src dep.words))=.ok ((),ss) := by
      rw [length,schedule]; exact absent
    have notes : retainedNotes (p.val.output (emit src dep.words))=.ok originalNotes := by
      rw [schedule]; exact notesEqual.trans oldNotes
    unfold eraseDedicatedCacheAfter
    rw [acquired]
    dsimp only [bind, Except.bind]
    rw [overwrite]
    simp only [need,if_true]
    rw [show decide (Licensed (emit src dep.words) p.val.words p.val.reads)=true from decide_eq_true licence]
    simp only [if_true]
    rw [cacheFree]
    dsimp only [bind,Except.bind]
    rw [oldNotes,notes]
    dsimp only [bind,Except.bind]
    rw [beq_self_eq_true]
    simp only [if_true]
    rw [roles]
    rfl,by rw [scheduled]; exact publish,by
      rw [scheduled,emit_size]; exact absence,by
      rw [scheduled]; exact notesEqual⟩
end CacheRemoval
#print axioms CacheRemoval.erasureSource
