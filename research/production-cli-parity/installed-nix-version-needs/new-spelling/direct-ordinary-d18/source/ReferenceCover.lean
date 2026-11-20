import ProjectedSpellingPool
import Patchelf.Elf.ClassDynamicRows
import LiveNameInfix
import Init.Data.List.Nat.Sublist
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded NeededReplacement
namespace NixReference
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- The registered raw-file query is exactly 32 contiguous bytes. -/
def starts (file key : ByteArray) : List Nat :=
  (List.range (file.size+1)).filter fun p =>
    p+32 ≤ file.size && file.extract p (p+32) == key

def query (file key : ByteArray) : Bool := !(starts file key).isEmpty

theorem mem_starts : p ∈ starts file key ↔
    p+32 ≤ file.size ∧ file.extract p (p+32) = key := by
  simp only [starts,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega,h⟩

theorem query_true : query file key = true ↔ ∃ p, p ∈ starts file key := by
  cases h : starts file key <;> simp [query,h]

/-- Only starts within 31 bytes of a planned write can acquire new matches.
The deliberately harmless extra starts at file offset zero avoid subtraction cases. -/
def halo (ws : Words) : List Nat := ws.flatMap fun (s,b) =>
  (List.range (b.size+31)).map (s.pos-31+·)

theorem in_halo (member : (s,b) ∈ ws) (lo : p < s.pos+b.size)
    (hi : s.pos < p+32) : p ∈ halo ws := by
  apply List.mem_flatMap.mpr ⟨(s,b),member,?_⟩
  apply List.mem_map.mpr ⟨p-(s.pos-31),List.mem_range.mpr (by omega),?_⟩
  omega

theorem untouched (valid : Licensed src ws []) (fit : p+32 ≤ src.size)
    (outside : p ∉ halo ws) :
    (emit src ws).extract p (p+32) = src.extract p (p+32) := by
  apply emit_read (reads := [⟨p,32⟩]) (s := ⟨p,32⟩) ?_ (by simp)
  refine ⟨valid.1,?_⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  refine ⟨fit,?_⟩
  intro w hw j lo hi
  exact False.elim (outside (in_halo hw (by dsimp at *; omega) (by dsimp at *; omega)))

/-- Original occurrence coverage and local candidate equations, never a scan
of a constructed target. `retained` explicitly registers intentional matches. -/
structure Covered (src : ByteArray) (ws : Words) (key : ByteArray) (retained : List Nat) : Prop where
  old : ∀ p ∈ starts src key, p ∉ retained → p ∈ halo ws
  boundary : ∀ p ∈ halo ws, p+32 ≤ src.size →
    (poolCells src ws ⟨p,32⟩ == key) = true → p ∈ retained

def qualify (src : ByteArray) (ws : Words) (key : ByteArray) (retained : List Nat) :
    Except String (PLift (Covered src ws key retained)) := do
  if old : ∀ p ∈ starts src key, p ∉ retained → p ∈ halo ws then
    if next : ∀ p ∈ halo ws, p+32 ≤ src.size →
        (poolCells src ws ⟨p,32⟩ == key) = true → p ∈ retained then
      return ⟨⟨old,next⟩⟩
    else throw "a write boundary can retain or create an unregistered reference"
  else throw "an original obsolete reference is outside cleanup writes"

theorem emitted_covered (valid : Licensed src ws []) (resource : Covered src ws key retained)
    (hit : p ∈ starts (emit src ws) key) : p ∈ retained := by
  obtain ⟨fit,eq⟩ := mem_starts.mp hit
  have fit : p+32 ≤ src.size := by simpa only [emit_size] using fit
  by_cases near : p ∈ halo ws
  · apply resource.boundary p near fit
    have cells := poolCells_emitted (s := ⟨p,32⟩) valid fit
    change (emit src ws).extract p (p+32) = _ at cells
    exact beq_iff_eq.mpr (cells.symm.trans eq)
  · apply Classical.byContradiction
    intro absent
    have original := mem_starts.mpr ⟨fit,(untouched valid fit near).symm.trans eq⟩
    exact near (resource.old p original absent)

theorem absent (valid : Licensed src ws []) (resource : Covered src ws key []) :
    query (emit src ws) key = false := by
  cases h : query (emit src ws) key with
  | false => rfl
  | true =>
    obtain ⟨p,hp⟩ := query_true.mp h
    exact False.elim (List.not_mem_nil (emitted_covered valid resource hp))

/-- An intentional source-backed occurrence protected by the same actual
writer license remains visible to the complete-file query. -/
theorem retained (valid : Licensed src ws [⟨p,32⟩])
    (hit : p ∈ starts src key) : query (emit src ws) key = true := by
  obtain ⟨fit,eq⟩ := mem_starts.mp hit
  apply query_true.mpr ⟨p,mem_starts.mpr ⟨by simpa using fit,?_⟩⟩
  exact (emit_read valid (s := ⟨p,32⟩) (by simp)).trans eq

theorem useful_absent (valid : Licensed src ws reads) (resource : Covered src ws key []) :
    ∃ out, DynamicRows.write src ws reads = .ok out ∧ query out key = false ∧
      ∀ area ∈ reads, area.bytes out = area.bytes src := by
  exact ⟨emit src ws,DynamicRows.write_useful valid,
    absent ⟨valid.1,by simp⟩ resource,fun _ mem => emit_read valid mem⟩

theorem query_iff_infix (width : key.size = 32) :
    query file key = true ↔ key.data.toList <:+: file.data.toList := by
  constructor
  · intro hit
    obtain ⟨p,hp⟩ := query_true.mp hit
    obtain ⟨_,eq⟩ := mem_starts.mp hp
    rw [← eq]
    exact LiveNameInfix.extract_infix file p (p+32)
  · intro hit
    obtain ⟨p,fit,points⟩ := List.infix_iff_getElem?.mp hit
    have bound : p+32 ≤ file.size := by simpa only [Array.length_toList,ByteArray.size_data,width,Nat.add_comm] using fit
    apply query_true.mpr ⟨p,mem_starts.mpr ⟨bound,?_⟩⟩
    apply ByteArray.ext_getElem
    · simp [ByteArray.size_extract,Nat.min_eq_left bound,width]
    · intro j hj hk
      rw [ByteArray.getElem_extract]
      have same := points j (by simpa only [Array.length_toList,ByteArray.size_data] using hk)
      have valid : p+j < file.size := by omega
      simpa [Nat.add_comm,ByteArray.getElem_eq_getElem_data,getElem?_pos,valid] using same

/-- A live decoded CString containing the registered hash forces query=true,
so absence cannot be demanded while retaining that name in a file-backed pool. -/
theorem live_query (backing : Span) (index : Nat) (name : ByteArray) (width : key.size = 32)
    (hit : (StringTable.mk (backing.bytes file)).lookup index = some name)
    (inside : key.data.toList <:+: name.data.toList) : query file key = true :=
  (query_iff_infix width).mpr (LiveNameInfix.file_contains file backing index name key hit inside)


/-- Intentional retained/new spelling is certified from a planned word, not
from a target scan, even when its former source occurrence is scrubbed. -/
theorem planned_query (width : key.size = 32) (valid : Licensed src ws reads)
    (member : (area,bytes) ∈ ws) (present : query bytes key = true) :
    query (emit src ws) key = true := by
  apply (query_iff_infix width).mpr
  have inside := (query_iff_infix width).mp present
  have actual := emit_word valid member
  rw [← actual] at inside
  exact inside.trans (LiveNameInfix.extract_infix _ _ _)

end NixReference
#print axioms NixReference.absent
#print axioms NixReference.retained

#print axioms NixReference.useful_absent
#print axioms NixReference.query_iff_infix
#print axioms NixReference.live_query
#print axioms NixReference.planned_query
