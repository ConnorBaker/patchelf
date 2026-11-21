import ModeVirtualFrame
open Patchelf.Elf ClassView StoredNeeded
namespace ModeObjects
def memory (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (s : Span) :
    Except String (PLift (objectPayload v (emit src ws) ls s=objectPayload v src ls s)) := do
  let last := ls.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s
  if zero : last.any (fun p => p.readable && p.zeroVA.pos≤s.pos && s.pos+s.len≤p.zeroVA.pos+p.zeroVA.len) then
    return ⟨by
      unfold objectPayload
      cases h : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
      | none => simp [last,h] at zero
      | some p => simpa [last,h] using (show _ from by simp_all [last])⟩
  let ⟨_,old,new⟩ ← protectedRead v src ws ls s.pos s.len
  return ⟨by unfold objectPayload; rw [new,old]⟩

def one (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (o : ObjectLocation) :
    Except String (PLift ((o.file.map (·.bytes (emit src ws)),objectPayload v (emit src ws) ls o.memory)=
      (o.file.map (·.bytes src),objectPayload v src ls o.memory))) := do
  let mem ← memory src ws v ls o.memory
  match h : o.file with
  | none => return ⟨by simp [mem.down]⟩
  | some s =>
    if keep : Licensed src ws [s] then return ⟨by simp [mem.down,emit_read keep (List.mem_singleton_self s)]⟩
    throw "original object file bytes conflict with tag write"

theorem mapM_eq {l : List α} {f g : α → Except String β} (h : ∀ a∈l, f a=g a) :
    l.mapM f=l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

def values (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (os : List ObjectLocation) :
    Except String (PLift (objectValues v (emit src ws) ls os=objectValues v src ls os)) := do
  let proof := fun i : Fin os.length => (one src ws v ls os[i]).toOption
  if good : ∀ i, (proof i).isSome then
    return ⟨by
      unfold objectValues
      apply mapM_eq
      intro o ho
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ho
      have frame := ((proof i).get (good i)).down
      change os[i]=o at hi
      rw [hi] at frame
      rw [Prod.mk.injEq] at frame
      simp only [frame.1,frame.2]⟩
  throw "original mapped object payload conflicts with tag writes"
end ModeObjects
#print axioms ModeObjects.values
