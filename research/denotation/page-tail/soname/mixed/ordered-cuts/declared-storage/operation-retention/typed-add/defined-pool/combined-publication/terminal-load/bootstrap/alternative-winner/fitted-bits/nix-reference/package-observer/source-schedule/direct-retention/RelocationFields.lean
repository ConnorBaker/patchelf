import Patchelf.Elf.SourceInsertion.RowDecoder
import Patchelf.Elf.SourceInsertion.Relocations
import NoteMemoryView
import AllocationBacking
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded DirectRelocations
namespace RetainedDirect

def programs (v : View) : List Span := (List.range v.segments.size).flatMap fun i =>
  DormantFrame.slots.map fun k => v.format.program.locate k (v.phBase i)

theorem program_read (h : Licensed src ws (programs v)) (i : Nat) (hi : i < v.segments.size) :
    v.format.field (emit src ws) v.format.program (v.phBase i) = v.format.field src v.format.program (v.phBase i) := by
  funext k
  exact DormantFrame.read_licensed _ _ _ h _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_map.mpr ⟨k,by cases k <;> simp [DormantFrame.slots],rfl⟩⟩) _

def row (f : Format) (src : ByteArray) (area : Span) (i : Nat) : Nat × Nat :=
  let get := f.field src f.dynamic (area.pos+i*f.dynamic.size)
  (get .tag,get .value)
def rowsAt (f : Format) (src : ByteArray) (area : Span) (n : Nat) :=
  ((List.range n).map (row f src area)).toArray
def cell (f : Format) (area : Span) (i : Nat) (k : Slot) :=
  f.dynamic.locate k (area.pos+i*f.dynamic.size)

def rowSpans (f : Format) (src : ByteArray) (area : Span) (n : Nat) :=
  (cell f area n .tag)::(List.range n).flatMap fun i =>
    cell f area i .tag :: (if tags.contains (row f src area i).1 then [cell f area i .value] else [])

private theorem filterMapEq {xs : List Nat} {a b : Nat → Nat × Nat} {k : Nat}
    (tagsEq : ∀ i ∈ xs, (a i).1 = (b i).1)
    (valEq : ∀ i ∈ xs, (a i).1=k → (a i).2=(b i).2) :
    (xs.map a).filter (·.1 == k) = (xs.map b).filter (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i hi => tagsEq i (by simp [hi])) (fun i hi => valEq i (by simp [hi]))
    have key := tagsEq x (by simp)
    by_cases isKey : (a x).1 = k
    · have eq := Prod.ext key (valEq x (by simp) isKey)
      simp [List.filter_cons,eq,tail]
    · simp [key.symm,isKey,tail]

theorem rows_decode {src : ByteArray} {f : Format} {area : Span} {n : Nat}
    (inside : area.within src.size) (whole : area.len % f.dynamic.size=0) (room : n<area.len/f.dynamic.size)
    (live : ∀ i < n, (row f src area i).1≠0) (stop : (row f src area n).1=0) :
    f.rows src area=.ok (rowsAt f src area n) := by
  apply CompactProof.decode_rows _ _ _ _ inside whole (by simpa [rowsAt] using room)
  · intro i
    have hi : i.val < n := by simpa [rowsAt] using i.isLt
    have eqx : (rowsAt f src area n)[i.val] = row f src area i := by simp [rowsAt]
    change (rowsAt f src area n)[i.val].1 ≠ 0 ∧ _ = (rowsAt f src area n)[i.val].1 ∧ _ = (rowsAt f src area n)[i.val].2
    rw [eqx]
    exact ⟨live i hi,rfl,rfl⟩
  · simpa [rowsAt,row] using stop

theorem rows_transfer {src ws f area n}
    (lic : Licensed src ws (rowSpans f src area n)) (inside : area.within src.size)
    (whole : area.len % f.dynamic.size=0) (room : n<area.len/f.dynamic.size)
    (live : ∀ i < n, (row f src area i).1≠0) (stop : (row f src area n).1=0) :
    ∃ rs, f.rows (emit src ws) area=.ok rs ∧ ∀ k ∈ tags, coord (rowsAt f src area n) k=coord rs k := by
  have tag (i) (hi : i ≤ n) : (row f (emit src ws) area i).1=(row f src area i).1 := by
    apply DormantFrame.read_licensed _ _ _ lic (cell f area i .tag)
    by_cases z : i=n
    · simp [rowSpans,z]
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),by simp⟩)
  have val (i) (hi : i < n) (h : (row f src area i).1 ∈ tags) :
      (row f (emit src ws) area i).2=(row f src area i).2 := by
    apply DormantFrame.read_licensed _ _ _ lic (cell f area i .value)
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [h]⟩)
  refine ⟨rowsAt f (emit src ws) area n,rows_decode (by simpa [Span.within] using inside) whole room
    (fun i hi => (tag i (by omega)) ▸ live i hi) ((tag _ (by omega)).trans stop),?_⟩
  intro k hk
  have eq := filterMapEq (k := k) (xs := List.range n)
    (a := row f src area) (b := row f (emit src ws) area) (fun i hi => (tag i (by simpa using Nat.le_of_lt (List.mem_range.mp hi))).symm)
    (fun i hi key => (val i (List.mem_range.mp hi) (key ▸ hk)).symm)
  unfold coord
  have filterEq : (rowsAt f src area n).filter (·.1 == k) = (rowsAt f (emit src ws) area n).filter (·.1 == k) := by
    apply Array.toList_inj.mp
    simpa [rowsAt] using eq
  rw [filterEq]
end RetainedDirect
