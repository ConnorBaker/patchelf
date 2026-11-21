import Frame
import MipsRowScan
import TagLaw
import IndexedRow
namespace Patchelf.Elf.ClassView.ModeSource
open StoredNeeded

def leftOf (area : Span) (i : Nat) : Span := ⟨area.pos,8*i⟩
def rightOf (area : Span) (i : Nat) : Span := ⟨area.pos+8*i+4,area.len-(8*i+4)⟩

private theorem scalar (f : Format) (mips : f.wide=false) (b : ByteArray) (base : Nat) :
    f.field b f.dynamic base .tag = f.read b base 4 ∧
    f.field b f.dynamic base .value = f.read b (base+4) 4 ∧ f.dynamic.size=8 := by
  rcases f with ⟨w,big⟩
  cases w with
  | false => exact ⟨rfl,rfl,rfl⟩
  | true => contradiction

/-- An entire DYNAMIC prefix follows from the original decoded rows, the one
    selected tag, and the two frame windows touching either side of that tag. -/
theorem rows_from_windows {f : Format} (width : f.wide=false) (src : ByteArray)
    (ws : Words) (reads : List Span) (lic : Licensed src ws reads) (area : Span)
    (rows : Array (Nat × Nat)) (seen : f.rows src area=.ok rows)
    (pick tag : Nat) (nonzero : tag ≠ 0) (idx : pick<rows.size)
    (one : ∀ i : Fin rows.size, (pathTag rows[i].1=true ↔ i.val=pick) ∧ rows[i].1≠0)
    (inside : area.within src.size) (whole : area.len%8=0) (room : rows.size<area.len/8)
    (left : leftOf area pick ∈ reads) (right : rightOf area pick ∈ reads)
    (chosen : f.field (emit src ws) f.dynamic (area.pos+pick*8) .tag=tag)
    (stop : f.field src f.dynamic (area.pos+rows.size*8) .tag=0) :
    f.rows (emit src ws) area = .ok (rows.map (tagOnly tag)) := by
  have stride := (scalar f width src 0).2.2
  have fits : area.pos+area.len≤src.size := by simpa [Span.within] using inside
  have same (off : Nat) (bound : off+4≤area.len) (side : off+4≤8*pick ∨ 8*pick+4≤off) :
      f.read (emit src ws) (area.pos+off) 4 = f.read src (area.pos+off) 4 := by
    rcases side with before|after
    · apply (leftOf area pick).read_congr (emit_read lic left) _ emit_size
      all_goals dsimp [leftOf]; omega
    · apply (rightOf area pick).read_congr (emit_read lic right) _ emit_size
      all_goals dsimp [rightOf]; omega
  apply CompactProof.decode_rows
  · simpa only [emit_size] using inside
  · simpa only [stride] using whole
  · simpa only [Array.size_map,stride] using room
  · intro j
    let i : Fin rows.size := ⟨j.val,by simpa only [Array.size_map] using j.isLt⟩
    have h := f.row_at src area seen (Array.getElem?_eq_getElem i.isLt)
    have eqT := congrArg Prod.fst h
    have eqV := congrArg Prod.snd h
    have selected := (one i).1
    have nz := (one i).2
    have small := i.isLt
    let base := area.pos+i.val*8
    have srcF := scalar f width src (area.pos+i.val*8)
    have outF := scalar f width (emit src ws) base
    have val : f.field (emit src ws) f.dynamic base .value = rows[i].2 := by
      rw [outF.2.1,show base+4=area.pos+(i.val*8+4) by dsimp [base]; omega,same _ (by omega) (by omega)]
      simpa only [stride,srcF.2.1,Nat.add_assoc] using eqV.symm
    simp only [Fin.getElem_fin,Array.getElem_map]
    change (tagOnly tag rows[i]).1≠0 ∧ f.field (emit src ws) f.dynamic (area.pos+i.val*f.dynamic.size) .tag=(tagOnly tag rows[i]).1 ∧
      f.field (emit src ws) f.dynamic (area.pos+i.val*f.dynamic.size) .value=(tagOnly tag rows[i]).2
    rw [stride]
    by_cases k : i.val=pick
    · simp only [tagOnly,selected.mpr k,if_true]
      exact ⟨nonzero,k ▸ chosen,val⟩
    · have no : pathTag rows[i].1 = false := Bool.eq_false_iff.mpr (fun p => k (selected.mp p))
      simp only [tagOnly,no,Bool.false_eq_true,if_false]
      refine ⟨nz,?_,val⟩
      rw [outF.1,same _ (by omega) (by omega)]
      simpa only [stride,srcF.1] using eqT.symm
  · simp only [Array.size_map,stride]
    have s := scalar f width src (area.pos+rows.size*8)
    rw [(scalar f width _ _).1,same _ (by omega) (by omega),← s.1,stop]
end Patchelf.Elf.ClassView.ModeSource
