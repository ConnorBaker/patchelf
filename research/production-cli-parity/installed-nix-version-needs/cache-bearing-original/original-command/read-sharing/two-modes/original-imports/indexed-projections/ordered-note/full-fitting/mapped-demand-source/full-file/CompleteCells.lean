import FullRoleDemands
import ShiftedRole
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
open NeededReplacement CacheFitImage CacheRoles Patchelf.Research.Soname
open VersionSupport VersionSupport.PoolRecords
namespace FitRights

/-- Reuse the translated-record and first-NUL rights on full original bytes. -/
def completeCells (src : ByteArray) (ws : Words) (v : View) (r t : PathNameRole) :
    Except String (PLift (FullCells src ws v r t)) := do
  let ⟨base,_⟩ ← marked (dynamicValue r.rows 0x6ffffffe "duplicate" "absent")
  let ⟨root⟩ ← demand (Root r base) "unsupported version root"
  let ⟨addr,ca⟩ ← marked (CacheFitImage.TwoMode.poolTag t.rows 5)
  let ⟨size,cn⟩ ← marked (CacheFitImage.TwoMode.poolTag t.rows 10)
  let ⟨pool,area⟩ ← marked (v.runtimeOrigin (some t.layers) src addr size)
  let ⟨es,read⟩ ← marked (demandRows v src r.layers r.rows r.pool)
  let ⟨rights⟩ ← allFacts (fun e : DemandEntry => do
    let ⟨rec⟩ ← allFacts (fun z : Span => record src ws v v r t base base z.pos) e.reads
    let ⟨file⟩ ← names src ws v r pool e.address 4
    let ⟨aux⟩ ← allFacts (fun z : Span => names src ws v r pool z.pos 8) e.reads.tail
    return PLift.up (And.intro rec (And.intro file aux))) es
  return ⟨base,addr,size,pool,es,root,read,ca,cn,area,
    fun e he => (rights e he).1,fun e he => (rights e he).2⟩
end FitRights
