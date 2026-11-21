import Worlds
import RuntimeElection
open Patchelf Elf ClassView Fields
namespace Fields.Columns
/-- An original physical window, translated by the actual insertion, supports
an affine loaded read when the source-planned page image selects that origin. -/
theorem loadedWindow (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (layers : List LoadPages)
    (va : Nat) (old : Span) (frame : Frame p m es old)
    (origin : pageOrigin layers ⟨va,old.len⟩=some (Surfaced p old).pos) :
    (projected v p es).runtimeOrigin (some layers) out va old.len=.ok (Surfaced p old) ∧
    (projected v p es).runtimeBytes (some layers) out va old.len=.ok (old.bytes p.staged) := by
  obtain ⟨z,hz,size,_,_,kept⟩ := image p m es hp
  rw [em] at hz; cases hz
  have bound : (Surfaced p old).pos+old.len≤out.size := by
    rw [size]
    obtain ⟨inside,side,_,_⟩ := frame
    unfold Surfaced physical; dsimp; split <;> omega
  have ro : (projected v p es).runtimeOrigin (some layers) out va old.len=.ok (Surfaced p old) := by
    simp only [View.runtimeOrigin,origin,need,decide_eq_true_eq,if_pos bound,pure,Except.pure,bind,Except.bind]
    rfl
  exact ⟨ro,by simp only [View.runtimeBytes,ro,kept old frame,pure,Except.pure]⟩

theorem loadedPool (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (layers : List LoadPages)
    (origin : pageOrigin layers ⟨m.addr,m.file.len⟩=some m.file.pos) :
    (projected v p es).runtimeOrigin (some layers) out m.addr m.file.len=.ok m.file ∧
    (projected v p es).runtimeBytes (some layers) out m.addr m.file.len=.ok m.payload := by
  obtain ⟨z,hz,size,pool,_,_⟩ := image p m es hp
  rw [em] at hz; cases hz
  have bound : m.file.pos+m.file.len≤out.size := by rw [size, hp.length]; exact hp.fit
  have ro : (projected v p es).runtimeOrigin (some layers) out m.addr m.file.len=.ok m.file := by
    simp only [View.runtimeOrigin,origin,need,decide_eq_true_eq,if_pos bound,pure,Except.pure,bind,Except.bind]
  exact ⟨ro,by simp only [View.runtimeBytes,ro,pool,pure,Except.pure]⟩

/-- Source schedule and page-origin geometry imply actual per-world DYNAMIC
and pool readings; no target reader is used in the premises. -/
theorem mappedRole (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (layers : List LoadPages) (root : Nat) (canonical : root=(projected v p es).pht.pos)
    (decl : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,d.len⟩])
    (dynamicOrigin : pageOrigin layers ⟨progs v p es dy .address,d.len⟩=some d.pos)
    (poolOrigin : pageOrigin layers ⟨m.addr,m.file.len⟩=some m.file.pos) :
    (projected v p es).mappedDynamic out layers root=.ok (progs v p es dy .address,rows) ∧
    (projected v p es).mappedPool out layers rows=.ok (m.addr,m.payload) := by
  let w := projected v p es
  obtain ⟨z,hz,size,_,_,_⟩ := image p m es hp
  rw [em] at hz; cases hz
  have dynBound : d.pos+d.len≤out.size := size ▸ hr.valid
  have origin : w.runtimeOrigin (some layers) out (progs v p es dy .address) d.len=.ok d := by
    simp only [View.runtimeOrigin,dynamicOrigin,need,decide_eq_true_eq,if_pos dynBound,pure,Except.pure,bind,Except.bind]
  have whole : d.len/p.format.dynamic.size*p.format.dynamic.size=d.len := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hr.aligned)
  have ext := (Patchelf.Research.MipsGrowth.dynamic_election v p m es hp g em
    (progs v p es dy .address) d rows di hd.addr decl hr "unused").1
  have active : w.activeRuntimeRows out (progs v p es dy .address) d.len (some layers)=.ok rows := by
    unfold View.activeRuntimeRows
    simp only [show w.format=p.format from rfl,whole,origin]
    simpa only [bind_pure] using activeRows p m es hp em d rows hr
  refine ⟨?_,?_⟩
  · unfold View.mappedDynamic View.readDynamicExtent
    rw [canonical,ext]
    change (do let rs ← w.activeRuntimeRows out (progs v p es dy .address) d.len (some layers); pure (progs v p es dy .address,rs)) = _
    rw [active]; rfl
  · have pool := (loadedPool v p m es hp em layers poolOrigin).2
    have tab : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok m.addr := by
      unfold dynamicValue; rw [hd.table]; rfl
    have sz : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok m.file.len := by
      unfold dynamicValue; rw [hd.size]; rfl
    simp only [View.mappedPool,tab,sz,bind,Except.bind,pool,pure,Except.pure]
end Fields.Columns
#print axioms Fields.Columns.mappedRole
