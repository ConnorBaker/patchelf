import Patchelf.Elf.ClassPathSlot

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

/-- Re-elect the actual runtime inputs. A consumer chooses its row/pool projection;
    failures of that projection need no source admission condition. -/
def projectRead (k : ByteArray → List Row → Array (Option ByteArray) → α) (src : ByteArray) :=
  (read src).map fun (r,_) => k (r.head.pool.file.bytes src) r.rows r.names

theorem set_fresh_project (s : Source v src text r ss i)
    (k : ByteArray → List Row → Array (Option ByteArray) → α) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      projectRead k out = .ok (k (r.head.pool.file.bytes src) (r.rows ++ [(29,i)]) r.names) := by
  obtain ⟨out,run,fresh,_⟩ := set_fresh s (page := page) (keepOld := keepOld)
  have raw := (setClassPath_stored s.viewSource s.preparation s.allocation (page := page) (keepOld := keepOld)).1
  have same := Except.ok.inj (run.symm.trans raw)
  have pool : r.head.pool.file.bytes out = r.head.pool.file.bytes src := by
    rw [same]
    exact StoredNeeded.emit_read s.allocation.2 (by simp [makePlan,Plan.frame])
  exact ⟨out,run,by simp [projectRead,fresh,pool,Except.map]⟩

end Patchelf.Elf.ClassView.StoredRunpath
