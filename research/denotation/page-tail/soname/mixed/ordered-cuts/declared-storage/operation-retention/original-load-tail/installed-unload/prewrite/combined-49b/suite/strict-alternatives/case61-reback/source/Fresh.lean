import Shadow
import HeaderProjection
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback

def slice (q : Demands) (size p n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := min n (size-p)) fun j => (q (p+j.val)).getD 0⟩
def field (q : Demands) (size : Nat) (f : Format) (s : Schema) (p : Nat) (k : Slot) :=
  let w := s.locate k p
  f.read (slice q size w.pos w.len) 0 w.len
def preview (q : Demands) (size : Nat) :=
  viewTables (slice q size 0 64) size (fun f => field q size f f.program)
    (fun f => field q size f f.sectionTable)

variable {b : ByteArray} {q : Demands}
theorem slice_eq (same : ∀ i, b[i]? = q i) (p n : Nat) :
    slice q b.size p n = b.extract p (p+n) := by
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract]; change (Array.ofFn _).size = _; rw [Array.size_ofFn]; omega
  · intro i hi hj
    have inside : p+i < b.size := by rw [ByteArray.size_extract] at hj; omega
    have eq := (same (p+i)).symm
    rw [getElem?_pos b (p+i) inside] at eq
    simp [slice,ByteArray.getElem_eq_getElem_data,ByteArray.data_extract,eq]
    rfl

theorem fields_eq (same : ∀ i, b[i]? = q i) (f : Format) (s : Schema) (p : Nat) (k : Slot) :
    f.field b s p k = field q b.size f s p k := by
  unfold Format.field field
  dsimp only
  rw [slice_eq same]
  simpa using readExtract f b (s.locate k p).pos (s.locate k p).len 0 (s.locate k p).len (by simp)

theorem preview_eq (same : ∀ i, b[i]? = q i) (large : 64 ≤ b.size)
    (id : identify (slice q b.size 0 64) = .ok f) : view b = preview q b.size := by
  have span : f.header.size ≤ 64 := by rcases f with ⟨c,e⟩; cases c <;> cases e <;> decide
  unfold view preview
  rw [viewHeader b _ _ _ _ _ rfl (slice_eq same 0 64).symm id span large]
  have adapt (s : Format → Schema) : (fun f => f.field b (s f)) = (fun f => field q b.size f (s f)) := by
    funext f p k; exact fields_eq same f (s f) p k
  rw [adapt Format.program,adapt Format.sectionTable]

def atView (q : Demands) (size : Nat) (v : View) (mode : ProgramTableUse) := do
  let row := fun i => field q size v.format v.format.program (v.phBase i)
  let some [(ls,pht)] := (← activeWorlds v row mode).lookup 4096 | throw "ambiguous 4 KiB LOAD activation"
  need (pht+v.pht.len ≤ size) "active program table outside file"
  return (ls,pht)

def selected (q : Demands) (size : Nat) (mode : ProgramTableUse) := do
  let v ← preview q size
  atView q size v mode

theorem selected_eq (same : ∀ i, b[i]? = q i) (large : 64 ≤ b.size)
    (id : identify (slice q b.size 0 64) = .ok f) (mode : ProgramTableUse) :
    (do let v ← view b; InitialLoadTail.activation v b mode) = selected q b.size mode := by
  unfold selected atView InitialLoadTail.activation
  rw [preview_eq same large id]
  have adapt (v : View) : (fun i => v.format.field b v.format.program (v.phBase i)) =
      (fun i => field q b.size v.format v.format.program (v.phBase i)) := by
    funext i k; exact fields_eq same _ _ _ _
  simp only [adapt]
  first | rfl | (apply bind_congr; intro v; apply bind_congr; intro worlds; generalize worlds.lookup 4096 = ws; rcases ws with _ | ⟨_ | ⟨⟨ls,pht⟩, _ | ⟨_,_⟩⟩⟩ <;> rfl)
abbrev sizeOfPlan (g : Geometry) (src raw : ByteArray) := src.size+g.shift+(livePool g src raw).size
abbrev address (g : Geometry) (p : Nat) := g.addr + (p-g.load.pos)
def world (b : ByteArray) (mode : ProgramTableUse) := do
  let v ← view b
  InitialLoadTail.activation v b mode
def observed (b : ByteArray) (mode : ProgramTableUse) (a : Nat) := do
  let (ls,_) ← world b mode
  let off ← initialOffset ls b.size a
  return (off,(off.bind (b[·]?)).getD 0)

end Reback
