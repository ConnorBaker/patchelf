import InstallReader
import AssignedSlice
import Frame
open Patchelf Elf ClassView StoredNeeded I386Insertion
namespace I386Image
structure SpliceFit (size cut d : Nat) (m : Move) : Prop where
  length : m.file.len=m.payload.size
  cutFits : cut≤size
  payload : m.file.pos+m.payload.size≤size+d

def Window (cut d : Nat) (m : Move) (q : Span) :=
  (q.pos+q.len≤cut ∨ cut≤q.pos) ∧
  (physical cut d q.pos+q.len≤m.file.pos ∨ m.file.pos+m.payload.size≤physical cut d q.pos)
instance : Decidable (Window c d m q) := by unfold Window; infer_instance

theorem shifted (b : ByteArray) (g : SpliceFit b.size cut d m) (q : Span)
    (within : q.pos+q.len≤b.size) (clear : Window cut d m q) :
    (Span.mk (physical cut d q.pos) q.len).bytes (installMoves b cut d #[m])=q.bytes b := by
  have installed : installMoves b cut d #[m] = copyPool m.payload (splice b cut d) m.file.pos := by
    simp [installMoves,copyPool,splice,g.length]; split <;> simp_all
  have available : m.file.pos+m.payload.size≤(splice b cut d).size := by
    rw [splice_size _ _ _ g.cutFits]; exact g.payload
  have sz : (installMoves b cut d #[m]).size = b.size+d := by
    rw [installed,copy_size _ _ _ available,splice_size _ _ _ g.cutFits]
  have side := clear.1
  have apart := clear.2
  have fit : physical cut d q.pos+q.len≤(installMoves b cut d #[m]).size := by
    rw [sz]; unfold physical; split <;> omega
  apply (ByteArray.extract_eq_extract_iff_getElem fit within).mpr
  intro i hi
  have affine : physical cut d q.pos+i=physical cut d (q.pos+i) := by
    unfold physical; split <;> split <;> omega
  have cell : (installMoves b cut d #[m])[physical cut d q.pos+i]? = b[q.pos+i]? := by
    rw [installed,copy_frame _ _ _ _ available (by omega),affine,splice_byte _ _ _ _ g.cutFits (by omega)]
  simpa [getElem?_pos,show physical cut d q.pos+i<(installMoves b cut d #[m]).size by omega,
    show q.pos+i<b.size by omega] using cell

def placed (src : ByteArray) (ws : Words) (cut d : Nat) (m : Move) :=
  installMoves (emit src ws) cut d #[m]

theorem projected (src : ByteArray) (ws : Words) (g : SpliceFit src.size cut d m) (q : Span)
    (within : q.pos+q.len≤src.size) (clear : Window cut d m q) :
    (Span.mk (physical cut d q.pos) q.len).bytes (placed src ws cut d m) =
      ModeVersions.assignedWindow src ws q within := by
  have sz : (emit src ws).size=src.size := emit_size
  exact (shifted _ (by simpa only [sz] using g) q (by simpa only [sz] using within) clear).trans (ModeVersions.window_eq ..)
end I386Image
#print axioms I386Image.projected
