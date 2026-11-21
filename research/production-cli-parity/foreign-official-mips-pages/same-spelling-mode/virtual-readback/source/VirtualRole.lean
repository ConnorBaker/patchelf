import StableView
open Patchelf Elf ClassView StoredNeeded
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
namespace ModeVirtual

theorem worlds_same (src : ByteArray) (ws : Words) (v : View)
    (program : ∀ i<v.segments.size, v.format.field (emit src ws) v.format.program (v.phBase i)=
      v.format.field src v.format.program (v.phBase i)) (use : ProgramTableUse) :
    phtWorlds v (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) use =
      phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) use := by
  have rows := List.map_congr_left fun i hi => program i (List.mem_range.mp hi)
  unfold phtWorlds
  rw [rows]

theorem extents_same (src : ByteArray) (ws : Words) (v : View) (origin : Nat)
    (kept : Licensed src ws [⟨origin,v.segments.size*v.format.program.size⟩])
    (fit : origin+v.segments.size*v.format.program.size≤src.size) :
    v.dynamicExtents (emit src ws) origin = v.dynamicExtents src origin := by
  have maps : (Array.range v.segments.size).map (fun i => v.format.field (emit src ws) v.format.program (origin+i*v.format.program.size)) =
      (Array.range v.segments.size).map (fun i => v.format.field src v.format.program (origin+i*v.format.program.size)) := by
    apply Array.map_congr_left
    intro i hi
    have bound : i<v.segments.size := by simpa using hi
    have field := fields src ws ⟨origin,v.segments.size*v.format.program.size⟩ kept fit
      v.format v.format.program (origin+i*v.format.program.size)
      (by change origin≤origin+i*v.format.program.size; omega)
      (by
        change origin+i*v.format.program.size+v.format.program.size≤origin+v.segments.size*v.format.program.size
        have z := Nat.mul_le_mul_right v.format.program.size (Nat.succ_le_of_lt bound)
        simp only [Nat.succ_mul] at z
        omega)
    exact field
  have eq := congrArg (fun (rs : Array (Slot → Nat)) => rs.filterMap fun row =>
    if row .kind == 2 then some (Span.mk (row .address) (row .fileSize)) else none) maps
  simpa only [View.dynamicExtents,Array.filterMap_map] using eq

theorem origin (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages)
    (addr : Nat) (area : Span) (mapped : pageOrigin layers ⟨addr,area.len⟩=some area.pos)
    (fit : area.pos+area.len≤src.size) :
    v.runtimeOrigin (some layers) (emit src ws) addr area.len=.ok area := by
  cases area
  simp [View.runtimeOrigin,mapped,need,emit_size,fit]
  rfl

/-- An original page-map origin and the independent physical row theorem
suffice for the actual virtual DYNAMIC reader on the written file. -/
theorem mapped_rows (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages)
    (phtOrigin addr length : Nat) (area : Span) (rows : Array (Nat×Nat))
    (kept : Licensed src ws [⟨phtOrigin,v.segments.size*v.format.program.size⟩])
    (fit : phtOrigin+v.segments.size*v.format.program.size≤src.size)
    (declared : v.dynamicExtents src phtOrigin=#[⟨addr,length⟩])
    (size : area.len=length/v.format.dynamic.size*v.format.dynamic.size)
    (mapped : pageOrigin layers ⟨addr,area.len⟩=some area.pos)
    (inside : area.pos+area.len≤src.size)
    (decoded : v.format.rows (emit src ws) area=.ok rows) :
    v.mappedDynamic (emit src ws) layers phtOrigin=.ok (addr,rows) := by
  have extents := extents_same src ws v phtOrigin kept fit
  have backing := origin src ws v layers addr area mapped inside
  unfold View.mappedDynamic
  rw [extents,declared]
  change (do let rs ← v.activeRuntimeRows (emit src ws) addr length (some layers); pure (addr,rs)) = _
  unfold View.activeRuntimeRows
  simp only [←size,backing]
  simp only [decoded,pure_bind]
  rfl

/-- The original affine origin is retained; no target read is a premise. -/
theorem mapped_pool (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages)
    (rows : Array (Nat×Nat)) (addr : Nat) (area : Span)
    (address : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok addr)
    (length : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok area.len)
    (mapped : pageOrigin layers ⟨addr,area.len⟩=some area.pos)
    (fit : area.pos+area.len≤src.size) (kept : Licensed src ws [area]) :
    v.mappedPool (emit src ws) layers rows=.ok (addr,area.bytes src) := by
  have backing := origin src ws v layers addr area mapped fit
  simp only [View.mappedPool,address,length,View.runtimeBytes,backing,
    emit_read kept (List.mem_singleton_self area),pure,Except.pure,bind,Except.bind]
end ModeVirtual
#print axioms ModeVirtual.mapped_rows
#print axioms ModeVirtual.mapped_pool
