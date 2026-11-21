import IndexSource
import ScalarWord
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace PoolIndex
variable {s : Start src raw force} (q : Second s)

theorem Second.scalar (r : PathIndex) (hr : r ∈ sitesOf q.next s.plan.base.pool.size)
    (width : r.field.len=q.next.format.word) :
    q.next.format.read q.result r.field.pos r.field.len=s.plan.base.pool.size := by
  apply Research.ShiftedRows.emitted_word _ _ _ width (width ▸ q.width r hr) (license_eq.mp q.license)
  apply List.mem_append_left
  apply List.mem_reverse.mpr
  apply List.mem_map.mpr
  exact ⟨(r,s.plan.base.pool.size),List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr hr,rfl⟩,rfl⟩

theorem Second.scalarMeaning (r : PathIndex) (hr : r ∈ sitesOf q.next s.plan.base.pool.size)
    (width : r.field.len=q.next.format.word) (retained : s.plan.area ∈ q.next.reads) :
    let code := q.next.format.read q.result r.field.pos r.field.len
    let bytes := s.plan.area.bytes q.result
    bytes.extract code (code+raw.size+1)=raw.push 0 ∧ (StringTable.mk bytes).lookup code=some (visible raw) := by
  dsimp only
  rw [q.scalar r hr width,←q.encoded r hr]
  exact q.referent r hr retained
end PoolIndex
