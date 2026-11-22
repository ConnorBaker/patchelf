import FixedFile
import RoleFootprint
import Patchelf.Elf.SourceInsertion.RowDecoder
open Patchelf Elf ClassView StoredNeeded
namespace StoredMeaning

def field (src : ByteArray) (ws : Words) (f : Format) (area : Span) (i : Nat) (k : Slot) :=
  (PoolIndex.sparseInput src ws).scalar f (f.dynamic.locate k (area.pos+i*f.dynamic.size))

structure Numeric (src : ByteArray) (ws : Words) (f : Format) (area : Span) (rows : Array (Nat × Nat)) : Prop where
  bound : area.within src.size
  whole : area.len%f.dynamic.size=0
  room : rows.size<area.len/f.dynamic.size
  live : ∀ i : Fin rows.size, rows[i].1≠0 ∧ field src ws f area i .tag=rows[i].1 ∧ field src ws f area i .value=rows[i].2
  stop : field src ws f area rows.size .tag=0

instance : Decidable (Numeric src ws f area rs) := decidable_of_iff
  (area.within src.size=true ∧ area.len%f.dynamic.size=0 ∧ rs.size<area.len/f.dynamic.size ∧
   (∀ i : Fin rs.size, rs[i].1≠0 ∧ field src ws f area i .tag=rs[i].1 ∧ field src ws f area i .value=rs[i].2) ∧
   field src ws f area rs.size .tag=0)
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.bound,h.whole,h.room,h.live,h.stop⟩⟩

theorem numeric_rows (n : Numeric src ws f area rs) : f.rows (emit src ws) area=.ok rs := by
  have transfer (i k) : field src ws f area i k =
      f.field (emit src ws) f.dynamic (area.pos+i*f.dynamic.size) k := by
    unfold field;rw [PoolIndex.sparse_eq];rfl
  apply CompactProof.decode_rows
  · simpa using n.bound
  · exact n.whole
  · exact n.room
  · simpa only [←transfer] using n.live
  · simpa only [←transfer] using n.stop

/-- The actual source and emitted active rows may use different pools and physical declarations.
    Each application binds exactly one table/pool pair, through the first numeric terminator. -/
theorem linked_effect (n : Numeric src ws f area rs) (fit : pool.pos+pool.len≤src.size)
    (readable : ∀ x ∈ rs.toList, pathStringTag x.1=true → ((StringTable.mk (pool.bytes src)).lookup x.2).isSome=true)
    (rights : Licensed src ws (rowReads src pool rs))
    (original : pathRoleStrings (pool.bytes src) rs=.ok names) :
    (do let rows ← f.rows (emit src ws) area; pathRoleStrings (pool.bytes (emit src ws)) rows) = .ok names := by
  rw [numeric_rows n]; exact (rows_emit fit readable rights).trans original

theorem origin_same (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,emit_size];split <;> rfl

theorem mapped_group (v : View) (tabOrigin : v.runtimeOrigin (some ls) src symAddr symSize=.ok tab)
    (poolOrigin : v.runtimeOrigin (some ls) src poolAddr poolSize=.ok pool)
    (original : StoredRunpath.names v.format (tab.bytes src) (pool.bytes src)=.ok ns)
    (tabFit : tab.pos+tab.len≤src.size) (fit : pool.pos+pool.len≤src.size) (rights : Licensed src ws (symReads src v.format tab pool)) :
    (do let b ← v.runtimeBytes (some ls) (emit src ws) symAddr symSize
        let p ← v.runtimeBytes (some ls) (emit src ws) poolAddr poolSize
        StoredRunpath.names v.format b p) = .ok ns := by
  simpa only [View.runtimeBytes,origin_same,tabOrigin,poolOrigin,pure_bind] using group_emit original tabFit fit rights

theorem mapped_effect (v : View)
    (tableOrigin : v.runtimeOrigin (some ls) src dynAddr (dynLen/v.format.dynamic.size*v.format.dynamic.size)=.ok area)
    (poolOrigin : v.runtimeOrigin (some ls) src poolAddr poolSize=.ok pool)
    (n : Numeric src ws v.format area rs) (fit : pool.pos+pool.len≤src.size)
    (readable : ∀ x ∈ rs.toList, pathStringTag x.1=true → ((StringTable.mk (pool.bytes src)).lookup x.2).isSome=true)
    (rights : Licensed src ws (rowReads src pool rs)) (original : pathRoleStrings (pool.bytes src) rs=.ok names) :
    (do let rows ← v.activeRuntimeRows (emit src ws) dynAddr dynLen (some ls)
        let p ← v.runtimeBytes (some ls) (emit src ws) poolAddr poolSize
        pathRoleStrings p rows)=.ok names := by
  simp only [View.activeRuntimeRows,View.runtimeBytes,origin_same,tableOrigin,poolOrigin,numeric_rows n,pure_bind]
  exact (rows_emit fit readable rights).trans original
end StoredMeaning
#print axioms StoredMeaning.mapped_effect
#print axioms StoredMeaning.mapped_group
