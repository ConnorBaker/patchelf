import ProjectedSpellingPool
import Patchelf.Elf.ClassViewFrame
import Patchelf.Elf.ClassCacheNotes
namespace Patchelf.Elf.ResolutionCache.Projection
open ClassView StoredNeeded NeededReplacement

def window (src : ByteArray) (ws : Words) (s : Span) : ByteArray :=
  if s.pos ≤ src.size then poolCells src ws ⟨s.pos,min s.len (src.size-s.pos)⟩ else ByteArray.empty

theorem window_eq (valid : Licensed src ws []) (s : Span) :
    s.bytes (emit src ws) = window src ws s := by
  unfold window
  split
  next h =>
    let short : Span := ⟨s.pos,min s.len (src.size-s.pos)⟩
    have eq := poolCells_emitted (s := short) valid (by dsimp [short]; omega)
    rw [← eq]
    simp only [Span.bytes,short]
    apply ByteArray.ext_getElem
    · simp [ByteArray.size_extract]; omega
    · intro i a b; simp only [ByteArray.getElem_extract]
  next h =>
    apply ByteArray.ext_getElem
    · simp [Span.bytes,ByteArray.size_extract]; omega
    · intro i a b; simp at b

def field (src : ByteArray) (ws : Words) (f : Format) (schema : Schema) (base : Nat) (slot : Slot) :=
  let s := schema.locate slot base
  f.read (window src ws s) 0 s.len

theorem field_eq (valid : Licensed src ws []) (f : Format) (schema : Schema) (base : Nat) (slot : Slot) :
    f.field (emit src ws) schema base slot = field src ws f schema base slot := by
  dsimp [field,Format.field]
  rw [← window_eq valid]
  apply Format.read_congr_at
  intro i hi
  simp only [Span.bytes,Nat.zero_add]
  rw [DormantFrame.extract_at _ _ _ i (by omega)]

private theorem header_le (f : Format) : f.header.size ≤ 64 := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide

private theorem header_prefix (bs : ByteArray) (f : Format) (slot : Slot) :
    f.field (bs.extract 0 64) f.header 0 slot = f.field bs f.header 0 slot := by
  apply Format.read_congr
  intro i hi
  have bounds := f.header.locate_bounds 0 slot
  have maxSize := header_le f
  simpa using DormantFrame.extract_at bs 0 64 _ (by omega)

def table (src : ByteArray) (ws : Words) :=
  viewTables (window src ws ⟨0,64⟩) src.size
    (fun f => field src ws f f.program) (fun f => field src ws f f.sectionTable)

private theorem prefix_tables (bs : ByteArray) (enough : 64 ≤ bs.size) (p s : Format → Nat → Slot → Nat) :
    viewTables bs bs.size p s = viewTables (bs.extract 0 64) bs.size p s := by
  have id : identify (bs.extract 0 64) = identify bs := by
    rw [← DormantFrame.identify_prefix (bs.extract 0 64), ByteArray.extract_extract]
    simpa using DormantFrame.identify_prefix bs
  simp only [viewTables,id,header_prefix bs]
  cases h : identify bs with
  | error _ => rfl
  | ok f =>
    have a := Nat.le_trans (header_le f) enough
    have b : f.header.size ≤ (bs.extract 0 64).size := by simp [ByteArray.size_extract,Nat.min_eq_left enough,header_le]
    simp only [bind, Except.bind, a, b, ↓reduceIte]

theorem view_eq (enough : 64 ≤ src.size) (valid : Licensed src ws []) :
    view (emit src ws) = table src ws := by
  unfold view table
  rw [prefix_tables (emit src ws) (by simpa only [emit_size]),← window_eq valid,emit_size]
  congr 1
  · funext f base slot
    exact field_eq valid _ _ _ _
  · funext f base slot
    exact field_eq valid _ _ _ _

end Patchelf.Elf.ResolutionCache.Projection
