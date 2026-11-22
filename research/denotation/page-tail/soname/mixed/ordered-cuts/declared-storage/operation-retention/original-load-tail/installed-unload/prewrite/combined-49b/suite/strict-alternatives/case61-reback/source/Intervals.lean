import Seed
import License
namespace Reback

def wants (g : Geometry) (src raw : ByteArray) (lo hi : Nat) : Demands := fun i =>
  if g.pool.file.pos+g.index ≤ i ∧ i < g.pool.file.pos+g.index+g.old.size+1 then some 0
  else if lo+g.shift ≤ i ∧ i < hi+g.shift then src[i-g.shift]?
  else if src.size+g.shift ≤ i then (livePool g src raw)[i-(src.size+g.shift)]? else none

theorem seed_meets (room : Room g src) (raw : ByteArray) (lo hi : Nat)
    (first : g.load.pos ≤ lo) (last : hi ≤ src.size) :
    Meets (wants g src raw lo hi) (seed g src raw) := by
  intro i byte h
  unfold wants at h
  split at h
  · rename_i span
    cases h
    exact seed_cleared room raw i span.1 span.2
  split at h
  · rename_i span
    have read := seed_copy room raw (i-g.shift) (by omega) (by omega)
    rwa [show i-g.shift+g.shift=i by omega,h] at read
  split at h
  · rename_i yes
    have read := seed_pool room raw (i-(src.size+g.shift))
    rwa [show src.size+g.shift+(i-(src.size+g.shift))=i by omega,h] at read
  contradiction

def afterStop (g : Geometry) := g.dyn.file.pos+(g.rows.size+1)*g.v.format.dynamic.size
def throughProgram (g : Geometry) := ((g.v.segments.find? (·.kind == 2)).map fun s => s.file.pos+s.file.len).getD 0
def rights (g : Geometry) (src raw : ByteArray) (force : Bool) (lo hi : Nat) :=
  writeWith src raw force g () (license (wants g src raw lo hi) g.v.format (src.size+g.shift+(livePool g src raw).size))

theorem effects (g : Geometry) (src raw : ByteArray) (force : Bool) (room : Room g src) (lo hi : Nat)
    (first : g.load.pos ≤ lo) (last : hi ≤ src.size) (fit : rights g src raw force lo hi = .ok ()) :
    ∃ out, writeWith src raw force g (seed g src raw) g.v.format.put = .ok out ∧
      out.size = src.size+g.shift+(livePool g src raw).size ∧
      (∀ i, lo ≤ i → i < hi → out[i+g.shift]? = src[i]?) ∧
      (∀ i, i < g.old.size+1 → out[g.pool.file.pos+g.index+i]? = some 0) ∧
      (∀ i, i < (livePool g src raw).size → out[src.size+g.shift+i]? = (livePool g src raw)[i]?) := by
  obtain ⟨out,write,sz,read⟩ := materialize src raw force g _ _ (seedSize room raw)
    (seed_meets room raw lo hi first last) fit
  have limit := room.erasure
  have terminal := room.terminal
  have gap := room.separate
  refine ⟨out,write,sz,?_,?_,?_⟩
  · intro i low high
    have valid : i < src.size := by omega
    rw [getElem?_pos src i valid]
    apply read
    simp only [wants,if_neg (by omega : ¬(g.pool.file.pos+g.index ≤ i+g.shift ∧
      i+g.shift < g.pool.file.pos+g.index+g.old.size+1)),
      if_pos (by omega : lo+g.shift ≤ i+g.shift ∧ i+g.shift < hi+g.shift),
      Nat.add_sub_cancel,getElem?_pos src i valid]
  · intro i lim
    apply read
    simp only [wants,if_pos (by omega : g.pool.file.pos+g.index ≤ g.pool.file.pos+g.index+i ∧
      g.pool.file.pos+g.index+i < g.pool.file.pos+g.index+g.old.size+1)]
  · intro i lim
    rw [getElem?_pos (livePool g src raw) i lim]
    apply read
    simp only [wants,if_neg (by omega : ¬(g.pool.file.pos+g.index ≤ src.size+g.shift+i ∧
      src.size+g.shift+i < g.pool.file.pos+g.index+g.old.size+1)),
      if_neg (by omega : ¬(lo+g.shift ≤ src.size+g.shift+i ∧ src.size+g.shift+i < hi+g.shift)),
      if_pos (by omega : src.size+g.shift ≤ src.size+g.shift+i),
      Nat.add_sub_cancel_left,getElem?_pos (livePool g src raw) i lim]
end Reback
