import MipsRoleAction
import MipsRowPrefix
namespace Patchelf.Elf.ClassView.MipsRemoval
open StoredNeeded MipsPrelude CompactProof

def wanted (f : Format) (name : ByteArray) (pool : ByteArray) (rows : Array DynRow) :=
  wantedRows f rows (fun r => keepDynamicRef [name] false r.1 (fun _ => (StringTable.mk pool).lookup r.2 |>.getD {}))

def extentFit (f : Format) (d : Span) := d.len / f.dynamic.size * f.dynamic.size

structure SourceRole (src : ByteArray) (ws : Words) (name : ByteArray) (v : View)
    (ls : List LoadPages) (origin : Nat) where
  d : Span
  raw : Array DynRow
  table : Span
  pool : Span
  addr : Nat
  size : Nat
  refs : Refs
  extent : v.dynamicExtents src origin = #[d]
  oldDynamic : v.mappedDynamic src ls origin = .ok (d.pos,raw)
  oldPool : v.mappedPool src ls raw = .ok (addr,pool.bytes src)
  oldRefs : refStrings (pool.bytes src) raw = .ok refs
  tableOrigin : v.runtimeOrigin (some ls) src d.pos (extentFit v.format d) = .ok table
  poolOrigin : v.runtimeOrigin (some ls) src addr size = .ok pool
  poolFrame : Licensed src ws [pool]
  rowPrefix : RowPrefix src ws v.format table (wanted v.format name (pool.bytes src) raw)
  newAddr : dynamicValue (wanted v.format name (pool.bytes src) raw) 5 "runtime string-table coordinate" "missing tag" = .ok addr
  newSize : dynamicValue (wanted v.format name (pool.bytes src) raw) 10 "runtime string-table coordinate" "missing tag" = .ok size
  strings : refStrings (pool.bytes src) (wanted v.format name (pool.bytes src) raw) = .ok (keptDynamicStrings [name] false refs)
  debug : mipsDebugWord v.format d.pos (wanted v.format name (pool.bytes src) raw) = mipsDebugWord v.format d.pos raw

private theorem origin_frame (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (addr n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) addr n = v.runtimeOrigin (some ls) src addr n := by
  cases h : pageOrigin ls ⟨addr,n⟩ with
  | none => simp [View.runtimeOrigin,h,Bind.bind,Except.bind]
  | some off => simp only [View.runtimeOrigin,h,emit_size]

theorem SourceRole.data (p : SourceRole src ws name v ls origin)
    (exts : v.dynamicExtents (emit src ws) origin = v.dynamicExtents src origin) :
    ∃ debug refs, 0 < (v.dynamicExtents src origin).size ∧ dataAt v src ls origin = .ok (debug,refs) ∧
      dataAt v (emit src ws) ls origin = .ok (debug,keptDynamicStrings [name] false refs) := by
  let next := wanted v.format name (p.pool.bytes src) p.raw
  have tab : v.runtimeOrigin (some ls) (emit src ws) p.d.pos (extentFit v.format p.d) = .ok p.table :=
    (origin_frame ..).trans p.tableOrigin
  have fresh : v.mappedDynamic (emit src ws) ls origin = .ok (p.d.pos,next) := by
    rw [View.mappedDynamic,exts,p.extent]
    change (do let rows ← v.activeRuntimeRows (emit src ws) p.d.pos p.d.len (some ls); pure (p.d.pos,rows)) = _
    change v.runtimeOrigin (some ls) (emit src ws) p.d.pos
      (p.d.len/v.format.dynamic.size*v.format.dynamic.size) = .ok p.table at tab
    have rd := p.rowPrefix.read p.poolFrame
    simp [View.activeRuntimeRows,tab,rd,next,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have poolEq : v.runtimeOrigin (some ls) (emit src ws) p.addr p.size = .ok p.pool := (origin_frame ..).trans p.poolOrigin
  have freshPool : v.mappedPool (emit src ws) ls next = .ok (p.addr,p.pool.bytes src) := by
    simp only [View.mappedPool,next,p.newAddr,p.newSize,View.runtimeBytes,poolEq,
      emit_read p.poolFrame (by simp : p.pool ∈ [p.pool]),Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine ⟨mipsDebugWord v.format p.d.pos p.raw,p.refs,by simp [p.extent],?_,?_⟩
  · simp [dataAt,p.oldDynamic,p.oldPool,p.oldRefs,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp [dataAt,fresh,freshPool,next,p.strings,p.debug,Bind.bind,Except.bind,Pure.pure,Except.pure]
end Patchelf.Elf.ClassView.MipsRemoval
