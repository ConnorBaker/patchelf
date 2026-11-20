import CoverSuccess
import PathScalarRecords
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Research Soname PathPublication Patchelf.Elf.NeededReplacement
namespace Patchelf.Research.ForceRole
def wordAt (f : Format) (src : ByteArray) (ws : Words) (area : Span) (i : Nat) (k : Slot) : Nat :=
  let s := f.dynamic.locate k (area.pos+i*f.dynamic.size)
  f.read (planned src ws s) 0 s.len

/-- On successful acquisition the actual rows contain exactly the separately planned tag/value cells. -/
theorem rowWords (h : qualifyFields f src ws area n=.ok out) :
    out.val=Array.ofFn (fun i : Fin n => (wordAt f src ws area i .tag,wordAt f src ws area i .value)) := by
  simp only [qualifyFields,demand,bind,Except.bind,pure,Except.pure] at h
  repeat' first | split at h | contradiction | cases h
  rfl

/-- Original scalar coordinates suffice even when the two selected tables start at different addresses. -/
theorem rows_of_words
    (x : qualifyFields f src xs s n=.ok old) (y : qualifyFields f src ys t n=.ok new)
    (cells : ∀ i : Fin n, wordAt f src ys t i .tag =
      (if pathTag (wordAt f src xs s i .tag) then 15 else wordAt f src xs s i .tag) ∧
      wordAt f src ys t i .value = wordAt f src xs s i .value) :
    new.val=old.val.map toRpath := by
  rw [rowWords x,rowWords y]
  apply Array.ext
  · simp
  · intro i hi hj
    have lt : i<n := by simpa using hi
    simp only [Array.getElem_ofFn,Array.getElem_map,toRpath]
    exact Prod.ext (cells ⟨i,lt⟩).1 (cells ⟨i,lt⟩).2
/-- Bounded original row cells, including the first inactive tag, license the parser's own projections. -/
structure RowResources (src : ByteArray) (ws : Words) (f : Format) (area : Span) (n : Nat) : Prop where
  cells : Licensed src ws (cellSupport ws ((List.range (n+1)).flatMap fun i =>
    let atSlot := fun k => f.dynamic.locate k (area.pos+i*f.dynamic.size)
    [atSlot .tag,atSlot .value]))
  shape : area.within src.size=true ∧ area.len%f.dynamic.size=0 ∧ n<area.len/f.dynamic.size
  live : ∀ i : Fin n, wordAt f src ws area i .tag≠0
  stop : wordAt f src ws area n .tag=0

theorem RowResources.acquire (resources : RowResources src ws f area n) :
    ∃ r, qualifyFields f src ws area n=.ok r := by
  obtain ⟨cells,shape,live,stop⟩ := resources
  unfold wordAt at live stop
  simp only [qualifyFields,demand,dif_pos cells,dif_pos shape,dif_pos live,dif_pos stop,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

abbrev originalRows (f : Format) (src : ByteArray) (ws : Words) (area : Span) (n : Nat) :=
  Array.ofFn fun i : Fin n => (wordAt f src ws area i .tag,wordAt f src ws area i .value)

/-- The two table acquisitions and the actual covered spelling producer succeed using only the
original ELF, two elected file coordinates, the two ordered schedules, and the request. -/
theorem row_source_success (ox : RowResources src xs f s n) (oy : RowResources src ys f t n)
    (cells : ∀ i : Fin n, wordAt f src ys t i .tag =
      (if pathTag (wordAt f src xs s i .tag) then 15 else wordAt f src xs s i .tag) ∧
      wordAt f src ys t i .value=wordAt f src xs s i .value)
    (vx : Licensed src xs []) (vy : Licensed src ys [])
    (bounds : old.pos+old.len≤src.size ∧ fresh.pos+fresh.len≤src.size)
    (one : ((originalRows f src xs s n).filter (fun r => pathTag r.1)).size=1) (textNonempty : text.isEmpty=false)
    (rights : Covered src xs ys old fresh (originalRows f src xs s n) text) :
    ∃ a b, qualifyFields f src xs s n=.ok a ∧ qualifyFields f src ys t n=.ok b ∧
      ∃ x, ∃ read : pathRoleStrings (poolCells src xs old) a.val=.ok x, ∃ next,
        fromPools src text xs ys vx vy old fresh a.val b.val x _ _
          (poolCells_emitted vx bounds.1) (poolCells_emitted vy bounds.2) read=.ok next := by
  obtain ⟨a,ha⟩ := ox.acquire
  obtain ⟨b,hb⟩ := oy.acquire
  have same := rowWords ha
  change a.val=originalRows f src xs s n at same
  rw [←same] at rights one
  obtain ⟨x,hx,_,_⟩ := forcedPlan _ _ _ a.val one (covered_iff.mp rights).1 (covered_iff.mp rights).2 textNonempty
  have success := fromPools_admits rights bounds ⟨rows_of_words ha hb cells,one,textNonempty⟩ vx vy
    (poolCells_emitted vx bounds.1) (poolCells_emitted vy bounds.2) hx
  refine ⟨a,b,ha,hb,x,hx,?_⟩
  cases h : fromPools src text xs ys vx vy old fresh a.val b.val x _ _
    (poolCells_emitted vx bounds.1) (poolCells_emitted vy bounds.2) hx with
  | ok z => exact ⟨z,rfl⟩
  | error e => simp [h,Except.isOk,Except.toBool] at success

end Patchelf.Research.ForceRole
#print axioms Patchelf.Research.ForceRole.RowResources.acquire
#print axioms Patchelf.Research.ForceRole.rows_of_words
#print axioms Patchelf.Research.ForceRole.row_source_success
