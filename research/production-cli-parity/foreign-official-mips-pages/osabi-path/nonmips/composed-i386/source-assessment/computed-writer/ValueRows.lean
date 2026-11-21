import AppendWrite
open Patchelf Elf ClassView
open Patchelf.Research.ClassWrites
namespace I386Insertion

def valueAt (rows : Array (Nat×Nat)) (index value : Nat) :=
  rows.mapIdx fun i row => (row.1,if i=index then value else row.2)

def Cells (f : Format) (src : ByteArray) (table : Span) (rows : Array (Nat×Nat)) : Prop :=
  ∀ i : Fin rows.size, rows[i].1≠0 ∧
    f.field src f.dynamic (table.pos+i.val*8) .tag=rows[i].1 ∧
    f.field src f.dynamic (table.pos+i.val*8) .value=rows[i].2

private theorem narrow (f : Format) (h : f.wide=false) (src : ByteArray) (base : Nat) :
    f.dynamic.locate .value base=⟨base+4,4⟩ ∧
    f.field src f.dynamic base .tag=f.read src base 4 ∧
    f.field src f.dynamic base .value=f.read src (base+4) 4 := by
  rcases f with ⟨wide,msb⟩
  cases wide with
  | false => exact ⟨rfl,rfl,rfl⟩
  | true => contradiction

/-- One actual DT value write changes exactly its indexed scalar, while keeping
    every tag, including the original terminator and spare, independently. -/
theorem value_source (f : Format) (width : f.wide=false) (src : ByteArray)
    (table : Span) (rows : Array (Nat×Nat)) (index value : Nat)
    (cell : table.pos+index*8+8≤src.size) (fits : value<256^4)
    (original : Cells f src table rows) :
    ∃ out, f.put src f.dynamic (table.pos+index*8) .value value=.ok out ∧
      out.size=src.size ∧ Cells f out table (valueAt rows index value) ∧
      ∀ i, f.field out f.dynamic (table.pos+i*8) .tag=
        f.field src f.dynamic (table.pos+i*8) .tag := by
  have loc := (narrow f width src (table.pos+index*8)).1
  obtain ⟨out,write,size,fields,_,frame⟩ := scalar f src f.dynamic
    (table.pos+index*8) .value value
    (by simp only [Fits,loc]; exact ⟨by omega,by omega,fits⟩)
  have tags (i : Nat) : f.field out f.dynamic (table.pos+i*8) .tag=
      f.field src f.dynamic (table.pos+i*8) .tag := by
    rw [(narrow f width out _).2.1,(narrow f width src _).2.1]
    apply read_shift
    intro j hj
    apply frame
    simp only [loc]
    by_cases before : i≤index
    · left; omega
    · right; omega
  refine ⟨out,write,size,?_,tags⟩
  intro i
  have bound : i.val<rows.size := by simpa only [valueAt,Array.size_mapIdx] using i.isLt
  have old := original ⟨i.val,bound⟩
  change rows[i.val].1≠0 ∧ f.field src f.dynamic (table.pos+i.val*8) .tag=rows[i.val].1 ∧
    f.field src f.dynamic (table.pos+i.val*8) .value=rows[i.val].2 at old
  have row : (valueAt rows index value)[i]=
      (rows[i.val].1,if i.val=index then value else rows[i.val].2) := by
    change (rows.mapIdx fun i row => (row.1,if i=index then value else row.2))[i.val]'(by simpa using bound) = _
    rw [Array.getElem_mapIdx]
  rw [row]
  refine ⟨old.1,?_,?_⟩
  · exact (tags i.val).trans old.2.1
  · change f.field out f.dynamic (table.pos+i.val*8) .value=if i.val=index then value else rows[i.val].2
    by_cases eq : i.val=index
    · rw [if_pos eq]
      simpa only [eq,if_pos rfl] using fields .value
    · rw [if_neg eq,←old.2.2]
      rw [(narrow f width out _).2.2,(narrow f width src _).2.2]
      apply read_shift
      intro j hj
      apply frame
      simp only [loc]
      by_cases before : i.val<index
      · left; omega
      · right; omega

/-- The two elected extent values follow the production order, including an
    aliased-index case: the later value wins without a disjointness premise. -/
theorem extent_source (f : Format) (width : f.wide=false) (src : ByteArray)
    (table : Span) (rows : Array (Nat×Nat)) (strtab strsz address length : Nat)
    (a : table.pos+strtab*8+8≤src.size) (b : table.pos+strsz*8+8≤src.size)
    (af : address<256^4) (bf : length<256^4) (original : Cells f src table rows) :
    ∃ out, (do let mid ← f.put src f.dynamic (table.pos+strtab*8) .value address
               f.put mid f.dynamic (table.pos+strsz*8) .value length)=.ok out ∧
      out.size=src.size ∧ Cells f out table (valueAt (valueAt rows strtab address) strsz length) ∧
      ∀ i, f.field out f.dynamic (table.pos+i*8) .tag=f.field src f.dynamic (table.pos+i*8) .tag := by
  obtain ⟨mid,first,sz,cells,tags⟩ := value_source f width src table rows strtab address a af original
  obtain ⟨out,last,sz',cells',tags'⟩ := value_source f width mid table _ strsz length (by simpa only [sz] using b) bf cells
  exact ⟨out,by simp only [first,bind,Except.bind];exact last,sz'.trans sz,cells',fun i => (tags' i).trans (tags i)⟩
end I386Insertion
#print axioms I386Insertion.value_source

#print axioms I386Insertion.extent_source
