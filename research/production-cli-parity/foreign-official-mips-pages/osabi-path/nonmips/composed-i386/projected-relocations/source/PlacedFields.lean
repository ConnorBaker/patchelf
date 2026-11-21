import SpliceWindow
import Headers
open Patchelf Elf ClassView StoredNeeded I386Insertion Fields.Columns
namespace I386Image

def sparse (src : ByteArray) (ws : Words) (q : Span) : ByteArray :=
  if fit : q.pos+q.len≤src.size then ModeVersions.assignedWindow src ws q fit else .empty

def sourceRow (src : ByteArray) (ws : Words) (f : Format) (schema : Schema) (old : Nat) : Values :=
  f.field (sparse src ws ⟨old,schema.size⟩) schema 0

theorem placed_size (src : ByteArray) (ws : Words) (g : SpliceFit src.size cut d m) :
    (placed src ws cut d m).size=src.size+d := by
  have hc : cut≤(emit src ws).size := by simpa only [emit_size] using g.cutFits
  have size := splice_size _ _ d hc
  have payload : m.file.pos + m.payload.size ≤ (splice (emit src ws) cut d).size := by
    rw [size,emit_size]; exact g.payload
  have eq : placed src ws cut d m = copyPool m.payload (splice (emit src ws) cut d) m.file.pos := by
    simp [placed,installMoves,copyPool,splice,g.length]; split <;> simp_all
  rw [eq,copy_size _ _ _ payload,size,emit_size]

theorem projected_field (src : ByteArray) (ws : Words) (g : SpliceFit src.size cut d m)
    (f : Format) (s : Schema) (old : Nat) (fits : old+s.size≤src.size)
    (clear : Window cut d m ⟨old,s.size⟩) :
    f.field (placed src ws cut d m) s (physical cut d old)=sourceRow src ws f s old := by
  have room : physical cut d old+s.size≤(placed src ws cut d m).size := by
    rw [placed_size src ws g]; unfold physical; split <;> omega
  funext k
  have wire := projected src ws g ⟨old,s.size⟩ fits clear
  rw [← f.field_bytes _ _ _ room k,wire]
  simp [sourceRow,sparse,fits]

def oldAt (cut d p : Nat) := if p<cut then p else p-d

def RowFits (size cut d : Nat) (m : Move) (schema : Schema) (base : Nat) : Prop :=
  let old := oldAt cut d base
  physical cut d old=base ∧ old+schema.size≤size ∧ Window cut d m ⟨old,schema.size⟩
instance : Decidable (RowFits size cut d m schema base) := by unfold RowFits; infer_instance

def rowAt (src : ByteArray) (ws : Words) (cut d : Nat) (f : Format) (schema : Schema)
    (base : Nat) : Values := sourceRow src ws f schema (oldAt cut d base)

theorem rowAt_eq (src : ByteArray) (ws : Words) (g : SpliceFit src.size cut d m)
    (ok : RowFits src.size cut d m schema base) :
    f.field (placed src ws cut d m) schema base = rowAt src ws cut d f schema base := by
  have read := projected_field src ws g f schema _ ok.2.1 ok.2.2
  rw [ok.1] at read
  exact read

end I386Image
#print axioms I386Image.rowAt_eq
