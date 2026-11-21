import PrefixInterval
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites Research.ProductionInsertion PoolAppend I386Image
namespace PrefixFamily

private instance (v : View) (src : ByteArray) (cell : Span) : Decidable (FitsGeometry v src cell 4096 (fun _=>False)) := by
  unfold FitsGeometry Origin.canMove ClassWrites.Fits
  simp only [false_implies,implies_true]
  infer_instance

def acquire (o : Source src old) (limit : Nat) : Except String (PLift (Interval o limit)) := do
  let cell : Span := ⟨o.cut,1⟩
  let ⟨aligned,pool,dyn,room,shift⟩ ← demand
    (o.v.format.field src o.v.format.sectionTable (o.v.shBase o.ds) .alignment=1 ∧
     o.pool.file.pos+o.pool.file.len≤src.size ∧
     o.dyn.file.pos+o.dyn.file.len≤src.size ∧ o.pool.file.len+limit+1≤4096 ∧
     alignment o.v src o.cut 4096=4096) "pool/shift"
  let occupied := occupied o.v
  let ⟨blocked⟩ ← demand (∃ i : Fin occupied.size, occupied[i].pos=o.cut ∧ 0<occupied[i].len) "vacant cut"
  let ⟨geometry⟩ ← demand (FitsGeometry o.v src cell 4096 (fun _=>False)) "original origin widths"
  let ⟨sizeFields,sizeLoad⟩ ← demand
    (FitsAll (moveSlots o.v {o.move with file := ⟨o.cut,o.pool.file.len+limit+1⟩}) src.size ∧
     FitsAll (loadSlots o.v o.load (o.v.format.field src o.v.format.program (o.v.phBase o.load) .fileSize +
          (o.pool.file.len+limit+1))) src.size) "largest value"
  let spans := (o.words 4096).map Prod.fst
  let ⟨ends,pairs,apart⟩ ← demand ((∀ s∈spans,s.pos+s.len≤src.size) ∧
    spans.Pairwise Apart ∧ ∀ s∈spans,Apart s o.dyn.file) "header field/DYNAMIC conflict"
  return ⟨⟨aligned,pool,dyn,room,shift,by
    obtain ⟨i,good⟩ := blocked
    exact ⟨_,Array.getElem_mem i.isLt,good⟩,geometry,sizeFields,sizeLoad,ends,pairs,apart⟩⟩

end PrefixFamily
