import CacheProjection
import PathScalarRecords
import SelectedWorld
open Patchelf.Elf ClassView StoredNeeded
open Patchelf.Research Soname PathPublication
open Patchelf.Elf.ResolutionCache.Projection
namespace CacheRoles

def worlds (src : ByteArray) (ws : Words) (v : View) :=
  phtWorlds v (fun i => field src ws v.format v.format.program (v.phBase i)) .both

theorem worlds_emitted (valid : Licensed src ws []) (v : View) :
    phtWorlds v (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) .both =
      worlds src ws v := by
  apply congrArg (fun p => phtWorlds v p .both)
  funext i k
  exact field_eq valid _ _ _ _

def extents (src : ByteArray) (ws : Words) (v : View) (origin : Nat) :=
  (Array.range v.segments.size).filterMap fun i =>
    let row := field src ws v.format v.format.program (origin+i*v.format.program.size)
    if row .kind == 2 then some (Span.mk (row .address) (row .fileSize)) else none

theorem extents_emitted (valid : Licensed src ws []) (v : View) (origin : Nat) :
    v.dynamicExtents (emit src ws) origin = extents src ws v origin := by
  simp only [View.dynamicExtents,extents,field_eq valid]

structure RuntimeRead (src : ByteArray) (ws : Words) (v : View) (layers : List LoadPages) (origin : Nat) where
  extent : Span
  rows : Array (Nat × Nat)
  poolAddr : Nat
  pool : ByteArray
  refs : PathStrings
  dynamic : v.mappedDynamic (emit src ws) layers origin = .ok (extent.pos,rows)
  bounds : v.dynamicExtents (emit src ws) origin = #[extent]
  poolRead : v.mappedPool (emit src ws) layers rows = .ok (poolAddr,pool)
  strings : pathRoleStrings pool rows = .ok refs

/-- Elect only source-planned program fields, source byte windows and row cells.
No emitted file reader is called by this acquisition. -/
def runtimeRead (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (v : View) (layers : List LoadPages) (origin n : Nat) :
    Except String (RuntimeRead src ws v layers origin) := do
  let exts := extents src ws v origin
  let some e := exts[0]? | throw "no projected runtime DYNAMIC"
  let ⟨one⟩ ← demand (exts = #[e]) "ambiguous projected runtime DYNAMIC"
  let width := e.len/v.format.dynamic.size*v.format.dynamic.size
  let ⟨area,backing⟩ ← marked (v.runtimeOrigin (some layers) src e.pos width)
  let ⟨rs,decoded⟩ ← qualifyFields v.format src ws area n
  let ⟨addr,ha⟩ ← marked (dynamicValue rs 5 "runtime string-table coordinate" "missing tag")
  let ⟨size,hs⟩ ← marked (dynamicValue rs 10 "runtime string-table coordinate" "missing tag")
  let ⟨poolArea,hp⟩ ← marked (v.runtimeOrigin (some layers) src addr size)
  let ⟨pool,bytes⟩ ← RuntimePathStop.originalSpan src ws poolArea
  let ⟨refs,strings⟩ ← marked (pathRoleStrings pool rs)
  have futureArea := (RuntimePathStop.sameOrigin v src ws layers e.pos width).trans backing
  have active : v.activeRuntimeRows (emit src ws) e.pos e.len (some layers) = .ok rs := by
    simp only [View.activeRuntimeRows,width] at futureArea ⊢
    simp only [futureArea,decoded,bind,Except.bind,pure,Except.pure]
  have bounds := (extents_emitted valid v origin).trans one
  have dyn : v.mappedDynamic (emit src ws) layers origin = .ok (e.pos,rs) := by
    change v.readDynamicExtent (emit src ws) (some layers)
      (v.dynamicExtents (emit src ws) origin) _ = _
    rw [bounds]
    change (do let a ← v.activeRuntimeRows (emit src ws) e.pos e.len (some layers)
               pure (e.pos,a)) = _
    rw [active]
    rfl
  have futurePool := (RuntimePathStop.sameOrigin v src ws layers addr size).trans hp
  return ⟨e,rs,addr,pool,refs,dyn,bounds,by
    simp only [View.mappedPool,ha,hs,View.runtimeBytes,futurePool,bind,Except.bind,pure,Except.pure]
    exact congrArg (fun b => Except.ok (addr,b)) bytes,strings⟩
end CacheRoles
#print axioms CacheRoles.runtimeRead
