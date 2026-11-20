import RoleDemandSource
import CacheNeed
import VersionNameUse
open Patchelf.Elf ClassView StoredNeeded MappedRequirements VersionSupport
open VersionSupport.PoolRecords NeededReplacement CacheRoles
namespace FitRights
/-- Source bytes at the old and proposed mapping, and rights for the planned writes.
The second address is allowed to differ by the change of VERNEED root. -/
structure RecordAt (src : ByteArray) (ws : Words) (old new : View)
    (r t : PathNameRole) (oldBase newBase addr : Nat) : Prop where
  above : oldBase ≤ addr
  aligned : (newBase + (addr-oldBase))%4 = 0
  fits : newBase+(addr-oldBase)+16 ≤ 256^new.format.word
  mapped : new.runtimeBytes (some t.layers) src (newBase+(addr-oldBase)) 16 =
    old.runtimeBytes (some r.layers) src addr 16
  retained : VirtualFrame src ws new t.layers (newBase+(addr-oldBase)) 16

/-- Only indices reached by the old header or auxiliary need retain their strings
in the source-selected new pool, including the first NUL. -/
def NameCell (src : ByteArray) (ws : Words) (old : View) (r : PathNameRole)
    (pool : Span) (addr field : Nat) : Prop :=
  ∀ raw, old.runtimeBytes (some r.layers) src addr 16 = .ok raw →
  let i := old.format.read raw field 4
  ∀ name, (StringTable.mk r.pool).lookup i = some name →
    (StringTable.mk (pool.bytes src)).lookup i = some name ∧
    Licensed src ws [⟨pool.pos+i,name.size+1⟩]

private theorem name_cells {pool : Span} {t : PathNameRole} (valid : Licensed src ws []) (bound : pool.pos+pool.len ≤ src.size)
    (projected : t.pool = poolCells src ws pool) (h : NameCell src ws old r pool va field) :
    NamesAt (image old src r base) (image new (emit src ws) t next) va field := by
  intro raw read name lookup
  obtain ⟨found,lic⟩ := h raw read name lookup
  change (StringTable.mk t.pool).lookup _ = some name
  rw [projected,← poolCells_emitted valid bound]
  exact VersionNameUse.retained bound found lic (List.mem_singleton_self _)

theorem role_cells {old new : View} {pool : Span} (original : Root r base) (proposed : Root t next) (fmt : new.format = old.format)
    (source : demandRows old src r.layers r.rows r.pool = .ok es)
    (valid : Licensed src ws []) (bound : pool.pos+pool.len ≤ src.size) (projected : t.pool = poolCells src ws pool)
    (records : ∀ e ∈ es, ∀ z ∈ e.reads, RecordAt src ws old new r t base next z.pos)
    (names : ∀ e ∈ es, NameCell src ws old r pool e.address 4 ∧
      ∀ z ∈ e.reads.tail, NameCell src ws old r pool z.pos 8) :
    ∃ ds, PathVersionNeeds.role src old r = .ok ds ∧ PathVersionNeeds.role (emit src ws) new t = .ok ds := by
  let a := image old src r base
  let b := image new (emit src ws) t next
  have chain := source
  unfold demandRows at chain
  rw [original] at chain
  change readDemandChain old src r.layers ⟨r.pool⟩ base = .ok es at chain
  have frame : ∀ e ∈ es, ValidEntry a b e := by
    intro e he
    refine ⟨fun z hz => ?_,name_cells valid bound projected (names e he).1,
      fun z hz => name_cells valid bound projected ((names e he).2 z hz)⟩
    have cert := records e he z hz
    exact ⟨cert.above,cert.aligned,cert.fits,(virtual_eq cert.retained).trans cert.mapped⟩
  have eq := role_ok a b r t rfl rfl original proposed fmt (by simp [a,b,image]) chain frame
  change PathVersionNeeds.role (emit src ws) new t = PathVersionNeeds.role src old r at eq
  refine ⟨es.map fun e => PathVersionNeeds.demand e.provider e.requirement,?_,?_⟩
  · simp [PathVersionNeeds.role,source,bind,Except.bind,pure,Except.pure]
  · rw [eq]; simp [PathVersionNeeds.role,source,bind,Except.bind,pure,Except.pure]
end FitRights
