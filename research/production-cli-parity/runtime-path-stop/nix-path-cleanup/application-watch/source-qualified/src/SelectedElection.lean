import MappedNameCells
import PathScalarRecords
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname Patchelf.Research.PathPublication
def programRowsArea (v : View) (atFile : Nat) : Span :=
  ⟨atFile,v.segments.size*v.format.program.size⟩

theorem programRow_same {v : View} {atFile : Nat}
    (keep : Licensed src ws [programRowsArea v atFile]) (i : Nat) (hi : i < v.segments.size) (k : Slot) :
    v.format.field (emit src ws) v.format.program (atFile+i*v.format.program.size) k =
      v.format.field src v.format.program (atFile+i*v.format.program.size) k := by
  let p := programRowsArea v atFile
  let s := v.format.program.locate k (atFile+i*v.format.program.size)
  have bounds := v.format.program.locate_bounds (atFile+i*v.format.program.size) k
  have fit := (keep.2 p (by simp [p])).1
  apply Span.read_congr p (emit_read keep (by simp [p])) fit (emit_size ..)
  · exact Nat.le_trans (by simp [p,programRowsArea]) bounds.1
  · have room := Nat.mul_le_mul_right v.format.program.size (Nat.succ_le_iff.mpr hi)
    simp only [Nat.succ_mul] at room
    exact Nat.le_trans bounds.2 (by dsimp [p,programRowsArea]; omega)

theorem programExtents_same {v : View} {atFile : Nat}
    (keep : Licensed src ws [programRowsArea v atFile]) :
    v.dynamicExtents (emit src ws) atFile = v.dynamicExtents src atFile := by
  apply Array.toList_inj.mp
  simp only [View.dynamicExtents,Array.toList_filterMap,Array.toList_range]
  have eqOn {xs : List Nat} {f g : Nat → Option Span} (h : ∀ x ∈ xs, f x = g x) :
      xs.filterMap f = xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filterMap_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
  apply eqOn
  intro i hi
  simp only [programRow_same keep i (List.mem_range.mp hi)]

theorem nameWorlds_same {v : View} (keep : Licensed src ws [programRowsArea v v.pht.pos]) :
    phtWorlds v (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) .both =
    phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both := by
  have rows : (List.range v.segments.size).map
      (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) =
      (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i)) := by
    apply List.map_congr_left
    intro i hi
    funext k
    exact programRow_same keep i (List.mem_range.mp hi) k
  simp only [phtWorlds,rows]

structure Election (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (origin : Nat) where
  extent : Span
  old : Array (Nat × Nat)
  fresh : Array (Nat × Nat)
  source : v.mappedDynamic src layers origin = .ok (extent.pos,old)
  output : v.mappedDynamic (emit src ws) layers origin = .ok (extent.pos,fresh)
  sourceExtent : v.dynamicExtents src origin = #[extent]
  outputExtent : v.dynamicExtents (emit src ws) origin = #[extent]

def electRows (n : Nat) (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (origin : Nat) :
    Except String (Election v src ws layers origin) := do
  let ⟨frame⟩ ← demand (Licensed src ws [programRowsArea v origin]) "changed elected program table"
  let exts := v.dynamicExtents src origin
  let some e := exts[0]? | throw "no runtime DYNAMIC"
  let ⟨one⟩ ← demand (exts = #[e]) "multiple runtime DYNAMIC segments"
  let width := e.len/v.format.dynamic.size*v.format.dynamic.size
  let ⟨area,selected⟩ ← marked (v.runtimeOrigin (some layers) src e.pos width)
  let ⟨old,source⟩ ← marked (v.format.rows src area)
  let ⟨fresh,output⟩ ← qualifyFields v.format src ws area n
  have targetExtent := (programExtents_same frame).trans one
  have targetArea := (sameOrigin v src ws layers e.pos width).trans selected
  have capture {b : ByteArray} {rows : Array (Nat × Nat)}
      (ext : v.dynamicExtents b origin = #[e]) (areaOf : v.runtimeOrigin (some layers) b e.pos width = .ok area)
      (decoded : v.format.rows b area = .ok rows) : v.mappedDynamic b layers origin = .ok (e.pos,rows) := by
    unfold View.mappedDynamic
    rw [ext]
    change (do let a ← v.activeRuntimeRows b e.pos e.len (some layers); pure (e.pos,a)) = .ok (e.pos,rows)
    unfold View.activeRuntimeRows
    simp only [width] at areaOf
    simp only [areaOf]
    simp only [decoded,bind,Except.bind,pure,Except.pure]
  return ⟨e,old,fresh,capture one selected source,capture targetExtent targetArea output,one,targetExtent⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.electRows
