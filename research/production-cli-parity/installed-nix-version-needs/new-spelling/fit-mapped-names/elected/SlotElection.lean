import SlotMapped
import SelectedElection
open Patchelf.Elf ClassView StoredNeeded MappedRequirements Patchelf.Research.Soname
namespace VersionSupport.PoolRecords

def electedDemands (v : View) (bs : ByteArray) (r : PathNameRole) := do
  let (_,rows) ← v.mappedDynamic bs r.layers r.phtOrigin
  let (_,pool) ← v.mappedPool bs r.layers rows
  let entries ← demandRows v bs r.layers rows pool
  return entries.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement

def ready (v : View) (src : ByteArray) (r : PathNameRole) (new : ByteArray)
    (area : Span) (ix n : Nat) : Except String {es : List DemandEntry //
    electedDemands v src r = .ok (es.map fun e => PathVersionNeeds.demand e.provider e.requirement) ∧
    electedDemands v (emit src (rangeWords src new area ix n)) r =
      .ok (es.map fun e => PathVersionNeeds.demand e.provider e.requirement)} := do
  let ws := rangeWords src new area ix n
  let e ← RuntimePathStop.electRows r.rows.size v src ws r.layers r.phtOrigin
  let ⟨(oldAddr,oldPool),oldRead⟩ ← marked (v.mappedPool src r.layers e.old)
  let ⟨old⟩ ← demand (e.old = r.rows ∧ oldPool = r.pool) "original role disagrees with DYNAMIC and pool"
  let coord := fun tag => dynamicValue e.fresh tag "runtime string-table coordinate" "missing tag"
  let ⟨addr,ha⟩ ← marked (coord 5)
  let ⟨len,hl⟩ ← marked (coord 10)
  let ⟨span,ho⟩ ← marked (v.runtimeOrigin (some r.layers) src addr len)
  let ⟨same⟩ ← demand (span.pos = area.pos ∧ span.len = area.len) "different mapped pool"
  have sa : span = area := by cases span; cases area; simp_all
  let ⟨physical⟩ ← demand (r.pool = area.bytes src ∧ area.pos+area.len ≤ src.size ∧ ix+n < area.len) "pool bounds"
  let base := (r.rows.find? (·.1 == 0x6ffffffe)).map Prod.snd |>.getD 0
  let ⟨root⟩ ← demand (Root r base) "version root"
  let ⟨ver⟩ ← demand (e.fresh.filter (·.1 == 0x6ffffffe) = r.rows.filter (·.1 == 0x6ffffffe)) "changed version root"
  let ⟨es,seen⟩ ← marked (readDemandChain v src r.layers ⟨r.pool⟩ base)
  let s := Slot.mk ix (ix+n) new
  let ⟨fits⟩ ← demand (ix ≤ ix+n ∧ ix+n < r.pool.size ∧ new.size ≤ (ix+n)-ix) "slot does not fit"
  let ⟨names⟩ ← demand (s.namesOK (image v src r base) es = true) "changed provider or requirement spelling"
  let ⟨records⟩ ← demand (recordsOK v src ws r base es = true) "version record frame"
  have kept := mapped_demands_emit v src new r e.fresh addr len area ix n base es ha hl
    (ho.trans (congrArg Except.ok sa)) physical.1 physical.2.1 physical.2.2 root ver seen fits names records
  have source : demandRows v src r.layers r.rows r.pool = .ok es := by
    unfold demandRows
    rw [root]; exact seen
  return ⟨es,by
    rw [old.1] at oldRead
    simp only [electedDemands,e.source,oldRead,old.1,old.2,source,bind,Except.bind,pure,Except.pure],by
    unfold electedDemands
    rw [show v.mappedDynamic (emit src (rangeWords src new area ix n)) r.layers r.phtOrigin =
      .ok (e.extent.pos,e.fresh) from e.output]
    exact kept⟩
end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.ready
