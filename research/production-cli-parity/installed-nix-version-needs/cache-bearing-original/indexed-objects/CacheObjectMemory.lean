import ObjectPayloadCertify
import CacheProjection
import ObjectJoin
open Patchelf.Elf ClassView StoredNeeded
namespace CacheObject
open VersionSupport

/-- A file-backed query elects one complete physical window on both page maps.
    This condition depends only on the original file size and the two acquired
    program layouts. -/
structure FileOrigin (src : ByteArray) (ws : Words) (v u : View)
    (old new : List LoadPages) (addr len : Nat) where
  area : Span
  before : v.runtimeOrigin (some old) src addr len = .ok area
  after : u.runtimeOrigin (some new) src addr len = .ok area
  fixed : physical src ws area

theorem origin_size (v : View) (ls : List LoadPages) (src dst : ByteArray) (h : dst.size = src.size) :
    v.runtimeOrigin (some ls) dst a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,h]; cases pageOrigin ls ⟨a,n⟩ <;> rfl

theorem FileOrigin.read (h : FileOrigin src ws v u ol nl a n) :
    u.runtimeBytes (some nl) (emit src ws) a n = v.runtimeBytes (some ol) src a n := by
  simp only [View.runtimeBytes,origin_size u nl src (emit src ws) (emit_size ..),h.after,h.before,
    emit_read (s := h.area) h.fixed (by simp)]

def zeroAt (ls : List LoadPages) (a : Span) : Bool :=
  (ls.reverse.find? (fun p => p.fileVA.overlaps a || p.zeroVA.overlaps a)).any fun p =>
    p.readable && p.zeroVA.pos ≤ a.pos && a.pos+a.len ≤ p.zeroVA.pos+p.zeroVA.len

theorem payload_shape (v : View) (src : ByteArray) (ls : List LoadPages) (a : Span) :
    objectPayload v src ls a = (if zeroAt ls a then pure (a.len,none) else do
      let b ← v.runtimeBytes (some ls) src a.pos a.len
      return (a.len,if b.data.all (· == 0) then none else some b)) := by
  unfold objectPayload zeroAt
  cases selected : ls.reverse.find? (fun p => p.fileVA.overlaps a || p.zeroVA.overlaps a)
  · rfl
  · rename_i p
    cases p.readable && decide (p.zeroVA.pos ≤ a.pos) && decide (a.pos+a.len ≤ p.zeroVA.pos+p.zeroVA.len) <;> rfl

def Payload (src : ByteArray) (ws : Words) (v u : View) (ol nl : List LoadPages) (a : Span) : Prop :=
  zeroAt ol a = zeroAt nl a ∧ (zeroAt ol a = false → Nonempty (FileOrigin src ws v u ol nl a.pos a.len))

theorem payload_eq (h : Payload src ws v u ol nl a) :
    objectPayload u (emit src ws) nl a = objectPayload v src ol a := by
  rw [payload_shape,payload_shape,← h.1]
  cases z : zeroAt ol a with
  | true => rfl
  | false =>
    obtain ⟨p⟩ := h.2 z
    simp only [Bool.false_eq_true,↓reduceIte,p.read]

def relocate (note : Nat) (o : ObjectLocation) : ObjectLocation :=
  {o with table := if o.table > note then o.table-1 else o.table}
def relocatedValue (note : Nat) (x : ObjectValue) : ObjectValue :=
  (if x.1 > note then x.1-1 else x.1, x.2)

theorem mapM_result (xs : List α) (f : β → γ) (op : α → Except String β) :
    xs.mapM (fun x => f <$> op x) = (xs.mapM op).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,ih]
    cases op x <;> cases xs.mapM op <;> rfl

theorem values_eq (os : List ObjectLocation) (note : Nat)
    (files : ∀ o ∈ os, ∀ a, o.file = some a → physical src ws a)
    (memory : ∀ o ∈ os, Payload src ws v u ol nl o.memory) :
    objectValues u (emit src ws) nl (os.map (relocate note)) =
      (objectValues v src ol os).map (List.map (relocatedValue note)) := by
  unfold objectValues
  rw [List.mapM_map,← mapM_result]
  apply mappedEq
  intro o ho
  have payload := payload_eq (memory o ho)
  have file : o.file.map (·.bytes (emit src ws)) = o.file.map (·.bytes src) := by
    cases h : o.file with
    | none => rfl
    | some a => exact congrArg some (emit_read (files _ ho a h) (by simp))
  simp only [Function.comp_apply,relocate,file,payload]
  cases objectPayload v src ol o.memory <;> rfl
end CacheObject
