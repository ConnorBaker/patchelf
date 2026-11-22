import Intervals
import Original
open Patchelf.Elf.ClassView
namespace Reback

theorem actual (g : Geometry) (src raw : ByteArray) (force : Bool)
    (election : fromSource src raw pure = .ok g) (room : Room g src) (lo hi : Nat)
    (first : g.load.pos ≤ lo) (last : hi ≤ src.size) (fit : rights g src raw force lo hi = .ok ()) :
    ∃ out, rebackPath src raw force = .ok out ∧
      out.size = src.size+g.shift+(livePool g src raw).size ∧
      (∀ i, lo ≤ i → i < hi → out[i+g.shift]? = src[i]?) ∧
      (∀ i, i < g.old.size+1 → out[g.pool.file.pos+g.index+i]? = some 0) ∧
      (∀ i, i < (livePool g src raw).size → out[src.size+g.shift+i]? = (livePool g src raw)[i]?) := by
  rw [real,source_bind,election]
  exact effects g src raw force room lo hi first last fit
end Reback
