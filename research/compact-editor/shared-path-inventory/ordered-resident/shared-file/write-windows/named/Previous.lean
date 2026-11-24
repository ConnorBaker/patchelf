import Include
import LegacyNamed
open Editor Header Dynamic FileReading Wheel
open private snapshot from Include
namespace Fit.Named
theorem previous (p : LegacyNamed.PathInput src ws) :
    ∃ q : PathInput src ws, project src ws = some q ∧
      fields q = (p.dyn,p.str,p.pool,p.words) ∧ q.fmt = format (src.extract 0 64) := by
  let val : Entry → Entry → ByteArray → List WordRow → Except String (Option Data) :=
    fun d s p rows => pure (some (d,s,p,rows))
  have obs : snapshot (emit src ws) = .ok (some (p.dyn,p.str,p.pool,p.words)) := p.table (some none) val
  obtain ⟨q,h,e⟩ := Option.map_eq_some_iff.mp (complete _ _ _ obs)
  exact ⟨q,h,e,q.formatAt.symm.trans p.formatAt⟩
end Fit.Named

namespace Fit.Named
def migrated (p : LegacyNamed.PathInput src ws) : PathInput src ws := ⟨p.dyn,p.str,p.pool,p.words,p.bytes,
  format (src.extract 0 64),p.formatAt,p.table⟩

theorem transported {p : PathInput src ws}
    (old : (LegacyNamed.project src ws).map migrated = some p) : project src ws = some p := by
  obtain ⟨prior,_,rfl⟩ := Option.map_eq_some_iff.mp old
  obtain ⟨q,selected,same,fmt⟩ := previous prior
  rw [selected]
  obtain ⟨d,s,p,w,_,f,_,_⟩ := q
  simp [fields] at same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  change f = _ at fmt
  clear selected old
  cases fmt
  rfl
end Fit.Named
