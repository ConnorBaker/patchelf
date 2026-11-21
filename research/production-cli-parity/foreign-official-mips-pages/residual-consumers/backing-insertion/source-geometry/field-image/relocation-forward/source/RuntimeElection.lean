import Runtime
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.MipsGrowth
open Fields.Columns

def plannedExtents (v : View) (p : PlacementImage) (es : List Assignment) : Array Span :=
  (Array.range (projected v p es).segments.size).filterMap fun i =>
    let row := progs v p es i
    if row .kind == 2 then some ⟨row .address,row .fileSize⟩ else none

/-- Source-planned DYNAMIC declaration and row cells reopen through the actual
runtime reader, including its contiguous backing fast path. -/
theorem dynamic_election (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (va : Nat) (d : Span) (rows : Array (Nat × Nat))
    (i : Fin (projected v p es).segments.size)
    (mapping : SoleMapping (progs v p es) (projected v p es).segments.size
      (p.staged.size+p.advance) va d i)
    (declarations : plannedExtents v p es = #[⟨va,d.len⟩])
    (cells : RowProfile p m es d rows) (why : String) :
    (projected v p es).dynamicExtents out (projected v p es).pht.pos = #[⟨va,d.len⟩] ∧
    (projected v p es).readDynamicExtent out none
      ((projected v p es).dynamicExtents out (projected v p es).pht.pos) why = .ok (va,rows) := by
  let w := projected v p es
  obtain ⟨b,hb,size,_,read,_⟩ := image p m es hp
  rw [em] at hb; cases hb
  have program := phtFields v p m es hp g em
  have decl : w.dynamicExtents out w.pht.pos = #[⟨va,d.len⟩] := by
    rw [←declarations]
    unfold View.dynamicExtents plannedExtents
    have maps : (Array.range w.segments.size).map (fun k => w.format.field out w.format.program (w.phBase k)) =
        (Array.range w.segments.size).map (progs v p es) := by
      apply Array.map_congr_left
      intro k hk
      exact program ⟨k,by simpa using hk⟩
    have projectedRows := congrArg (fun (rs : Array (Slot → Nat)) => rs.filterMap fun row =>
      if row .kind == 2 then some (Span.mk (row .address) (row .fileSize)) else none) maps
    simpa only [Array.filterMap_map] using projectedRows
  have decoded := activeRows p m es hp em d rows cells
  have backed := sourceBacking v p m es hp g em va d i mapping
  have whole : d.len/p.format.dynamic.size*p.format.dynamic.size=d.len := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero cells.aligned)
  refine ⟨decl,?_⟩
  change w.backing out va d.len = .ok d at backed
  unfold View.readDynamicExtent
  rw [decl]
  change (do let rs ← w.activeRuntimeRows out va d.len none; pure (va,rs)) = _
  unfold View.activeRuntimeRows
  simp only [show w.format=p.format from rfl,whole,View.runtimeOrigin]
  rw [backed]
  simp only [decoded,pure_bind]
  rfl
end Patchelf.Research.MipsGrowth
#print axioms Patchelf.Research.MipsGrowth.dynamic_election
