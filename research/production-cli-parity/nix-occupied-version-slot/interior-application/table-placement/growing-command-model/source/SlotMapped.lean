import SlotEmit
import RewriteEmit
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
open Patchelf.Research.PathRange
namespace VersionSupport.PoolRecords

def rangeWords (src new : ByteArray) (pool : Span) (ix n : Nat) : Words :=
  let slot : Span := ⟨pool.pos+ix,n+1⟩
  [(slot,rewritePathRange (slot.bytes src) 0 n new)]

abbrev Coord (rows : Array (Nat × Nat)) (tag value : Nat) :=
  dynamicValue rows tag "runtime string-table coordinate" "missing tag" = .ok value

private theorem keptOrigin (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (addr len : Nat) : v.runtimeOrigin (some layers) (emit src ws) addr len =
      v.runtimeOrigin (some layers) src addr len := by
  cases h : pageOrigin layers ⟨addr,len⟩ <;> simp [View.runtimeOrigin,h,bind,Except.bind]

theorem mappedPool_emit (v : View) (src new : ByteArray) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) (addr len : Nat) (area : Span) (ix n : Nat)
    (strtab : Coord rows 5 addr) (strsz : Coord rows 10 len)
    (origin : v.runtimeOrigin (some layers) src addr len = .ok area)
    (backed : area.pos+area.len ≤ src.size) (inside : ix+n < area.len) :
    v.mappedPool (emit src (rangeWords src new area ix n)) layers rows =
      .ok (addr,rewritePathRange (area.bytes src) ix (ix+n) new) := by
  have after : v.runtimeOrigin (some layers) (emit src (rangeWords src new area ix n)) addr len = .ok area := by
    exact (keptOrigin ..).trans origin
  simp only [Coord] at strtab strsz
  simp only [View.mappedPool,strtab,strsz,bind,Except.bind,View.runtimeBytes,after,pure,Except.pure]
  exact congrArg (fun b => Except.ok (addr,b)) (emit_pool src new area ix n backed inside)

/-- Starting at the supplied rows, fetch the pool from emitted file bytes using
    their actual DT_STRTAB and DT_STRSZ, then interpret the version demand chain. -/
theorem mapped_demands_emit (v : View) (src new : ByteArray) (r : PathNameRole)
    (rows : Array (Nat × Nat)) (addr len : Nat) (area : Span) (ix n base : Nat)
    (es : List DemandEntry)
    (strtab : Coord rows 5 addr) (strsz : Coord rows 10 len)
    (origin : v.runtimeOrigin (some r.layers) src addr len = .ok area)
    (sourcePool : r.pool = area.bytes src)
    (backed : area.pos+area.len ≤ src.size) (inside : ix+n < area.len)
    (root : Root r base) (version : rows.filter (·.1 == 0x6ffffffe) = r.rows.filter (·.1 == 0x6ffffffe))
    (seen : readDemandChain v src r.layers ⟨r.pool⟩ base = .ok es)
    (fits : (Slot.mk ix (ix+n) new).fits ⟨r.pool⟩)
    (names : (Slot.mk ix (ix+n) new).namesOK (image v src r base) es = true)
    (records : recordsOK v src (rangeWords src new area ix n) r base es = true) :
    let out := emit src (rangeWords src new area ix n)
    (do
      let (_,pool) ← v.mappedPool out r.layers rows
      let entries ← demandRows v out r.layers rows pool
      return entries.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement) =
      .ok (es.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement) := by
  dsimp only
  rw [mappedPool_emit _ _ _ _ _ _ _ _ _ _ strtab strsz origin backed inside]
  let s : Slot := ⟨ix,ix+n,new⟩
  let t := {r with rows, pool := (s.pool ⟨r.pool⟩).bytes}
  have result := s.role_emit v src (rangeWords src new area ix n) r t base es root version rfl rfl
    seen fits names records
  simpa only [PathVersionNeeds.role,t,s,Slot.pool,sourcePool,bind,Except.bind] using result

end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.mapped_demands_emit
