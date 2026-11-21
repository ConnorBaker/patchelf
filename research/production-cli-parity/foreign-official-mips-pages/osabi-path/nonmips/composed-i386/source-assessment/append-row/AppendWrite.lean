import AppendRow
open Patchelf Elf ClassView
open Patchelf.Research.ClassWrites
namespace I386Insertion
private theorem locations (f : Format) (width : f.wide=false) (base : Nat) :
    f.dynamic.locate .tag base=⟨base,4⟩ ∧ f.dynamic.locate .value base=⟨base+4,4⟩ := by
  rcases f with ⟨wide,msb⟩
  cases wide with
  | false => exact ⟨rfl,rfl⟩
  | true => contradiction

/-- The exact two scalar writes used at insertDynamicString's elected row. -/
def writeRow (f : Format) (src : ByteArray) (base tag index : Nat) := do
  let mid ← f.put src f.dynamic base .tag tag
  f.put mid f.dynamic base .value index

theorem writeRow_source (f : Format) (width : f.wide=false) (src : ByteArray)
    (base tag index : Nat) (bound : base+8≤src.size) (tagFits : tag<256^4)
    (indexFits : index<256^4) :
    ∃ out, writeRow f src base tag index=.ok out ∧ out.size=src.size ∧
      f.field out f.dynamic base .tag=tag ∧ f.field out f.dynamic base .value=index ∧
      ∀ q, q+4≤base ∨ base+8≤q → f.read out q 4=f.read src q 4 := by
  have loc := locations f width base
  obtain ⟨mid,first,sz,tf,_,tframe⟩ := scalar f src f.dynamic base .tag tag
    (by simp only [Fits,loc.1]; exact ⟨by omega,by omega,tagFits⟩)
  obtain ⟨out,last,sz',vf,_,vframe⟩ := scalar f mid f.dynamic base .value index
    (by simp only [Fits,loc.2,sz]; exact ⟨by omega,by omega,indexFits⟩)
  refine ⟨out,?_,sz'.trans sz,?_,?_,?_⟩
  · simp only [writeRow,first]; exact last
  · rw [vf,if_neg (by decide : Slot.tag≠Slot.value),tf,if_pos rfl]
  · rw [vf,if_pos rfl]
  · intro q hq
    apply read_shift
    intro j hj
    exact (vframe _ (by simpa only [loc.2] using (show q+j<base+4 ∨ base+8≤q+j by omega))).trans
      (tframe _ (by simpa only [loc.1] using (show q+j<base ∨ base+4≤q+j by omega)))

/-- Original stop/spare geometry and scalar bounds produce an appended decoded
prefix through the actual field writer. No emitted reader is an admission test. -/
theorem appendRow_source (f : Format) (width : f.wide=false) (src : ByteArray)
    (table : Span) (rows : Array (Nat×Nat)) (tag index : Nat)
    (inside : table.pos+table.len≤src.size) (whole : table.len%8=0)
    (room : rows.size+1<table.len/8)
    (cells : ∀ i : Fin rows.size, rows[i].1≠0 ∧
      f.field src f.dynamic (table.pos+i.val*8) .tag=rows[i].1 ∧
      f.field src f.dynamic (table.pos+i.val*8) .value=rows[i].2)
    (spare : f.field src f.dynamic (table.pos+(rows.size+1)*8) .tag=0)
    (nonzero : tag≠0) (tagFits : tag<256^4) (indexFits : index<256^4) :
    ∃ out, writeRow f src (table.pos+rows.size*8) tag index=.ok out ∧ out.size=src.size ∧
      f.rows out table=.ok (rows.push (tag,index)) ∧
      (∀ i : Fin (rows.push (tag,index)).size, (rows.push (tag,index))[i].1≠0 ∧
        f.field out f.dynamic (table.pos+i.val*8) .tag=(rows.push (tag,index))[i].1 ∧
        f.field out f.dynamic (table.pos+i.val*8) .value=(rows.push (tag,index))[i].2) ∧
      f.field out f.dynamic (table.pos+(rows.size+1)*8) .tag=0 := by
  obtain ⟨out,written,sz,t,v,frame⟩ := writeRow_source f width src (table.pos+rows.size*8) tag index (by omega) tagFits indexFits
  have narrow (bs : ByteArray) (at_ : Nat) :
      f.dynamic.size=8 ∧ f.field bs f.dynamic at_ .tag=f.read bs at_ 4 ∧
        f.field bs f.dynamic at_ .value=f.read bs (at_+4) 4 := by
    rcases f with ⟨wide,msb⟩
    cases wide with
    | false => exact ⟨rfl,rfl,rfl⟩
    | true => contradiction
  have stride := (narrow src 0).1
  have active : ∀ i : Fin (rows.push (tag,index)).size, (rows.push (tag,index))[i].1≠0 ∧
      f.field out f.dynamic (table.pos+i.val*8) .tag=(rows.push (tag,index))[i].1 ∧
      f.field out f.dynamic (table.pos+i.val*8) .value=(rows.push (tag,index))[i].2 := by
    intro i
    have hi : i.val<rows.size+1 := by simpa only [Array.size_push] using i.isLt
    by_cases prior : i.val<rows.size
    · have old := cells ⟨i.val,prior⟩
      have eq : (rows.push (tag,index))[i]=rows[i.val] := by simp [Array.getElem_push,prior]
      rw [eq]
      refine ⟨old.1,?_,?_⟩
      · rw [(narrow out _).2.1,frame _ (Or.inl (by omega)),←(narrow src _).2.1]
        exact old.2.1
      · rw [(narrow out _).2.2,frame _ (Or.inl (by omega)),←(narrow src _).2.2]
        exact old.2.2
    · have last : i.val=rows.size := by omega
      have eq : (rows.push (tag,index))[i]=(tag,index) := by simp [Array.getElem_push,prior]
      rw [eq,last]
      exact ⟨nonzero,t,v⟩
  have terminated : f.field out f.dynamic (table.pos+(rows.size+1)*8) .tag=0 := by
      rw [(narrow out _).2.1,frame _ (Or.inr (by omega)),←(narrow src _).2.1]
      exact spare
  refine ⟨out,written,sz,?_,active,terminated⟩
  apply CompactProof.decode_rows
  · simp only [Span.within,sz,decide_eq_true_eq]; exact inside
  · simpa only [stride] using whole
  · simpa only [Array.size_push,stride] using room
  · simpa only [stride] using active
  · simpa only [Array.size_push,stride] using terminated
theorem appended_install (f : Format) (width : f.wide=false) (src : ByteArray)
    (table : Span) (rows : Array (Nat×Nat)) (tag index cut advance : Nat) (m : Move)
    (inside : table.pos+table.len≤src.size) (whole : table.len%8=0)
    (room : rows.size+1<table.len/8)
    (cells : ∀ i : Fin rows.size, rows[i].1≠0 ∧
      f.field src f.dynamic (table.pos+i.val*8) .tag=rows[i].1 ∧
      f.field src f.dynamic (table.pos+i.val*8) .value=rows[i].2)
    (spare : f.field src f.dynamic (table.pos+(rows.size+1)*8) .tag=0)
    (nonzero : tag≠0) (tagFits : tag<256^4) (indexFits : index<256^4)
    (cutFits : cut≤src.size) (side : table.pos+table.len≤cut ∨ cut≤table.pos)
    (len : m.file.len=m.payload.size) (payload : m.file.pos+m.payload.size≤src.size+advance)
    (apart : physical cut advance table.pos+table.len≤m.file.pos ∨
      m.file.pos+m.payload.size≤physical cut advance table.pos) :
    ∃ out, (do let staged ← writeRow f src (table.pos+rows.size*8) tag index
               pure (installMoves staged cut advance #[m]))=.ok out ∧
      f.rows out ⟨physical cut advance table.pos,table.len⟩=.ok (rows.push (tag,index)) := by
  obtain ⟨staged,written,sz,_,active,last⟩ := appendRow_source f width src table rows tag index
    inside whole room cells spare nonzero tagFits indexFits
  refine ⟨installMoves staged cut advance #[m],?_,?_⟩
  · rw [written]; rfl
  · apply install_rows f width staged table (rows.push (tag,index)) cut advance m
    · simpa only [sz] using inside
    · exact whole
    · simpa only [Array.size_push] using room
    · exact active
    · simpa only [Array.size_push] using last
    · simpa only [sz] using cutFits
    · exact side
    · exact len
    · rw [splice_size _ _ _ (by simpa only [sz] using cutFits),sz]; exact payload
    · exact apart
end I386Insertion
#print axioms I386Insertion.appendRow_source
#print axioms I386Insertion.appended_install
