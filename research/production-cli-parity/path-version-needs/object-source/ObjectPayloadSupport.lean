import VirtualRecord
import Patchelf.Elf.ClassObjects
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport

/-- Enroll only bytes actually consumed after the reader's zero-fill shortcut. -/
def PayloadFrame (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages) (area : Span) : Prop :=
  match layers.reverse.find? (fun p => p.fileVA.overlaps area || p.zeroVA.overlaps area) with
  | some page => if page.readable && page.zeroVA.pos ≤ area.pos &&
      area.pos+area.len ≤ page.zeroVA.pos+page.zeroVA.len then True
      else VirtualFrame src ws v layers area.pos area.len
  | none => VirtualFrame src ws v layers area.pos area.len

theorem objectPayload_eq (h : PayloadFrame src ws v layers area) :
    objectPayload v (emit src ws) layers area = objectPayload v src layers area := by
  cases selected : layers.reverse.find? (fun p => p.fileVA.overlaps area || p.zeroVA.overlaps area) with
  | none =>
    simp only [PayloadFrame,selected] at h
    simp only [objectPayload,selected]
    rw [virtual_eq h]
  | some page =>
    simp only [PayloadFrame,selected] at h
    simp only [objectPayload,selected]
    split
    · rfl
    · rename_i branch
      simp only [branch, Bool.false_eq_true, ↓reduceIte] at h
      rw [virtual_eq h]

theorem objectValues_eq (objects : List ObjectLocation)
    (files : ∀ obj ∈ objects, ∀ area, obj.file = some area → physical src ws area)
    (memory : ∀ obj ∈ objects, PayloadFrame src ws v layers obj.memory) :
    objectValues v (emit src ws) layers objects = objectValues v src layers objects := by
  unfold objectValues
  apply mappedEq
  intro obj member
  have fileEq : obj.file.map (fun a => a.bytes (emit src ws)) = obj.file.map (fun a => a.bytes src) := by
    cases hf : obj.file with
    | none => rfl
    | some area =>
      simp only [Option.map_some]
      exact congrArg some (emit_read (files obj member area hf) (by simp))
  simp only [fileEq,objectPayload_eq (memory obj member)]
end VersionSupport
#print axioms VersionSupport.objectPayload_eq
#print axioms VersionSupport.objectValues_eq
