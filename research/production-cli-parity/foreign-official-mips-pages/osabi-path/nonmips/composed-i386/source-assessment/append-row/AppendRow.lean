import InstallReader
import ScalarRead
import RowDecoder
open Patchelf Elf ClassView
namespace I386Insertion
private theorem narrow (f : Format) (width : f.wide=false) (bs : ByteArray) (base : Nat) :
    f.dynamic.size=8 ∧ f.field bs f.dynamic base .tag=f.read bs base 4 ∧
      f.field bs f.dynamic base .value=f.read bs (base+4) 4 := by
  rcases f with ⟨wide,msb⟩
  cases wide with
  | false => exact ⟨rfl,rfl,rfl⟩
  | true => contradiction

/-- The actual installation carries the decoded prefix at its transported file
origin. The hypotheses describe its original scalar cells and placement bounds. -/
theorem install_rows (f : Format) (width : f.wide=false) (src : ByteArray)
    (table : Span) (rows : Array (Nat×Nat)) (cut advance : Nat) (m : Move)
    (inside : table.pos+table.len≤src.size) (whole : table.len%8=0)
    (room : rows.size<table.len/8)
    (cells : ∀ i : Fin rows.size, rows[i].1≠0 ∧
      f.field src f.dynamic (table.pos+i.val*8) .tag=rows[i].1 ∧
      f.field src f.dynamic (table.pos+i.val*8) .value=rows[i].2)
    (stop : f.field src f.dynamic (table.pos+rows.size*8) .tag=0)
    (cutFits : cut≤src.size)
    (side : table.pos+table.len≤cut ∨ cut≤table.pos)
    (len : m.file.len=m.payload.size)
    (payload : m.file.pos+m.payload.size≤(splice src cut advance).size)
    (apart : physical cut advance table.pos+table.len≤m.file.pos ∨
      m.file.pos+m.payload.size≤physical cut advance table.pos) :
    let out := installMoves src cut advance #[m]
    f.rows out ⟨physical cut advance table.pos,table.len⟩=.ok rows := by
  intro out
  have stride := (narrow f width src 0).1
  have sz : out.size=(splice src cut advance).size := by
    have installed : out = copyPool m.payload (splice src cut advance) m.file.pos := by
      simp [out,installMoves,copyPool,splice]
      split <;> simp_all
    rw [installed,copy_size _ _ _ payload]
  have oldSize := splice_size src cut advance cutFits
  have reads (off : Nat) (fits : off+4≤table.len) :
      f.read out (physical cut advance table.pos+off) 4=f.read src (table.pos+off) 4 := by
    have origin : physical cut advance (table.pos+off)=physical cut advance table.pos+off := by
      unfold physical; split <;> split <;> omega
    rw [← origin]
    apply install_read f src cut advance m ⟨table.pos+off,4⟩ cutFits len payload
    · dsimp only; omega
    · dsimp only; rcases side with h|h <;> omega
    · dsimp only; rw [origin]; omega
  apply CompactProof.decode_rows
  · change (decide (physical cut advance table.pos+table.len≤out.size))=true
    rw [decide_eq_true_eq,sz,oldSize]
    unfold physical; split <;> omega
  · simpa only [stride] using whole
  · simpa only [stride] using room
  · intro i
    obtain ⟨nz,t,v⟩ := cells i
    have lim := i.isLt
    have tn := narrow f width out (physical cut advance table.pos+i.val*8)
    have to := narrow f width src (table.pos+i.val*8)
    rw [to.2.1] at t
    rw [to.2.2] at v
    refine ⟨nz,?_,?_⟩
    · simpa only [stride,tn.2.1,to.2.1] using (reads (i.val*8) (by omega)).trans t
    · simp only [stride,tn.2.2,to.2.2] at *
      simpa only [Nat.add_assoc] using (reads (i.val*8+4) (by omega)).trans v
  · have target := (narrow f width out (physical cut advance table.pos+rows.size*8)).2.1
    have original := (narrow f width src (table.pos+rows.size*8)).2.1
    rw [original] at stop
    simpa only [stride,target] using (reads (rows.size*8) (by omega)).trans stop
end I386Insertion
#print axioms I386Insertion.install_rows
