import MoveWords
open Patchelf Elf ClassView StoredNeeded Patchelf.Research Growth
namespace PoolAppend
def Source.loadSize (o : Source src text) :=
  o.v.format.field src o.v.format.program (o.v.phBase o.load) .fileSize + o.area.len
def Source.words (o : Source src text) (d : Nat) :=
  moveWords o.v o.move o.load o.loadSize ++ roomWords o.v src o.area.pos d
structure Prefix (o : Source src text) (page : Nat) where
  d : Nat
  positive : 0 < d
  room : makeRoom o.v src src o.area (max 1 page)=.ok (d,emit src (roomWords o.v src o.area.pos d))
  moved : (do
    let mut out ← writeMove o.v src (emit src (roomWords o.v src o.area.pos d)) o.move none
    for k in [Slot.fileSize,.memorySize] do
      out ← o.v.format.put out o.v.format.program (o.v.phBase o.load) k o.loadSize
    pure out)=.ok (emit src (o.words d))
  rows : o.dyn.file.bytes (emit src (o.words d))=o.dyn.file.bytes src

def Source.prefix (o : Source src text) (page : Nat) : Except String (Prefix o page) := do
  let d := advance o.v src o.area (max 1 page)
  letI : Decidable (FitsGeometry o.v src o.area (max 1 page) (fun _ => False)) := by
    unfold FitsGeometry Origin.canMove ClassWrites.Fits
    simp only [false_implies, implies_true]
    infer_instance
  if h : FitsGeometry o.v src o.area (max 1 page) (fun _ => False) ∧ free o.v src o.area=false ∧ 0<d ∧
      FitsAll (moveSlots o.v o.move) src.size ∧ FitsAll (loadSlots o.v o.load o.loadSize) src.size ∧
      Licensed src (o.words d) [o.dyn.file] then
    let ⟨geom,occ,pos,mf,lf,lic⟩ := h
    return ⟨d,pos,room_assignment _ _ _ _ geom occ,by
      rw [Source.words,emit_append]
      exact move_prefix _ _ _ _ _ _ (by simpa only [emit_size] using mf) (by simpa only [emit_size] using lf),
      emit_read lic (by simp)⟩
  else throw "insufficient source allocation, field or DYNAMIC read rights"
end PoolAppend
#print axioms PoolAppend.Source.prefix
