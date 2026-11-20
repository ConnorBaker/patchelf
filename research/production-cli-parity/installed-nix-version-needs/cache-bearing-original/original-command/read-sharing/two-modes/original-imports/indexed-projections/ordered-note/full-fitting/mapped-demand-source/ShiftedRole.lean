import NeedRecordCells
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement CacheFitImage CacheRoles
open Patchelf.Research.Soname VersionSupport VersionSupport.PoolRecords
namespace FitRights
private def record (src : ByteArray) (ws : Words) (v new : View) (r t : PathNameRole)
    (base next pos : Nat) : Except String (PLift (RecordAt src ws v new r t base next pos)) := do
  let va := next+(pos-base)
  let ⟨ok⟩ ← demand (base≤pos ∧ va%4=0 ∧ va+16≤256^new.format.word) "version address bounds"
  let ⟨raw,read⟩ ← marked (v.runtimeBytes (some r.layers) src pos 16)
  let ⟨other,picked⟩ ← marked (new.runtimeBytes (some t.layers) src va 16)
  let ⟨same⟩ ← demand (raw.data=other.data) "different original bytes at proposed backing"
  let ⟨frame⟩ ← virtualFrame src ws new t.layers va 16
  return ⟨⟨ok.1,ok.2.1,ok.2.2,by rw [read]; exact picked.trans (congrArg Except.ok (ByteArray.ext same).symm),frame⟩⟩

private def names (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole)
    (pool : Span) (pos field : Nat) : Except String (PLift (NameCell src ws v r pool pos field)) := do
  let ⟨raw,atPos⟩ ← marked (v.runtimeBytes (some r.layers) src pos 16)
  let i := v.format.read raw field 4
  let ⟨name,lookup⟩ ← stored ((StringTable.mk r.pool).lookup i)
  let ⟨target,lookup2⟩ ← stored ((StringTable.mk (pool.bytes src)).lookup i)
  let ⟨eq⟩ ← demand (name.data=target.data) "different name at proposed pool"
  let ⟨right⟩ ← demand (Licensed src ws [⟨pool.pos+i,name.size+1⟩]) "changed mapped version name"
  return ⟨by
    intro bytes seen; cases Except.ok.inj (seen.symm.trans atPos)
    dsimp only; intro n read; cases Option.some.inj (read.symm.trans lookup)
    exact ⟨lookup2.trans (congrArg some (ByteArray.ext eq).symm),right⟩⟩

def checkShift (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v : View) (r t : PathNameRole) :
    Except String {ds // PathVersionNeeds.role src v r=.ok ds ∧ PathVersionNeeds.role (emit src ws) v t=.ok ds} := do
  let ⟨base,source⟩ ← marked (dynamicValue r.rows 0x6ffffffe "duplicate" "absent")
  let ⟨next,target⟩ ← marked (dynamicValue t.rows 0x6ffffffe "duplicate" "absent")
  let ⟨roots⟩ ← demand (Root r base ∧ Root t next) "unsupported version roots"
  let ⟨addr,_⟩ ← marked (dynamicValue t.rows 5 "duplicate pool" "no pool")
  let ⟨size,_⟩ ← marked (dynamicValue t.rows 10 "duplicate size" "no size")
  let ⟨pool,_⟩ ← marked (v.runtimeOrigin (some t.layers) src addr size)
  let ⟨bound⟩ ← demand (pool.pos+pool.len≤src.size) "pool bounds"
  let ⟨model⟩ ← demand (t.pool.data=(poolCells src ws pool).data) "projected pool differs"
  let ⟨es,read⟩ ← marked (demandRows v src r.layers r.rows r.pool)
  let ⟨rights⟩ ← allFacts (fun e : DemandEntry => do
    let ⟨records⟩ ← allFacts (fun s : Span => record src ws v v r t base next s.pos) e.reads
    let ⟨file⟩ ← names src ws v r pool e.address 4
    let ⟨aux⟩ ← allFacts (fun s : Span => names src ws v r pool s.pos 8) e.reads.tail
    return PLift.up (And.intro records (And.intro file aux))) es
  let ds := es.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement
  return ⟨ds,by
    have before : PathVersionNeeds.role src v r = .ok ds := by simp [PathVersionNeeds.role,ds,read,bind,Except.bind,pure,Except.pure]
    obtain ⟨d,a,b⟩ := role_cells roots.1 roots.2 rfl read valid bound (ByteArray.ext model)
      (fun e he => (rights e he).1) (fun e he => (rights e he).2)
    cases Except.ok.inj (a.symm.trans before)
    exact ⟨before,b⟩⟩
end FitRights
