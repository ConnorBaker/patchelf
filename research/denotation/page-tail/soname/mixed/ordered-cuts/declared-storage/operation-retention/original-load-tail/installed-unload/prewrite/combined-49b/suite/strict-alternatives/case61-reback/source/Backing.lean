import Actual
import Fresh
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback
def covers (ls : List LoadPages) (g : Geometry) (size lo hi delta : Nat) :=
  (List.range (hi-lo)).all fun j =>
    ((initialOffset ls size (address g (lo+j))).toOption == some (some (lo+j+delta)))

theorem at_origin {ls g size lo hi delta} (h : covers ls g size lo hi delta=true)
    (p : Nat) (low : lo ≤ p) (high : p < hi) :
    initialOffset ls size (address g p) = .ok (some (p+delta)) := by
  simp only [covers,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have eq := h (p-lo) (by omega)
  rw [show lo+(p-lo)=p by omega] at eq
  cases e : initialOffset ls size (address g p) <;> simp_all [Except.toOption]

theorem fitted (g : Geometry) (src raw : ByteArray) (force : Bool) (q : Demands) (lo hi : Nat)
    (election : fromSource src raw pure = .ok g) (room : Room g src)
    (first : g.load.pos ≤ lo) (last : hi ≤ src.size) (fields : rights g src raw force lo hi = .ok ())
    (bytes : shadow g src raw force = .ok q) (header : 64 ≤ sizeOfPlan g src raw)
    (identified : identify (slice q (sizeOfPlan g src raw) 0 64) = .ok f) :
    ∃ out, rebackPath src raw force=.ok out ∧
      (∀ i, i < g.old.size+1 → out[g.pool.file.pos+g.index+i]? = some 0) ∧
      (∀ i, i < (livePool g src raw).size → out[src.size+g.shift+i]? = (livePool g src raw)[i]?) ∧
      ∀ mode old original next active,
        world src mode=.ok (old,original) → covers old g src.size lo hi 0=true →
        selected q (sizeOfPlan g src raw) mode=.ok (next,active) →
        covers next g (sizeOfPlan g src raw) lo hi g.shift=true →
        ∀ p, lo ≤ p → p < hi →
        ∃ value, observed src mode (address g p)=.ok (some p,value) ∧
          observed out mode (address g p)=.ok (some (p+g.shift),value) := by
  obtain ⟨out,write,sz,cells⟩ := shadow_exact room raw force q bytes
  obtain ⟨y,wy,_,copied,clear,pool⟩ := effects g src raw force room lo hi first last fields
  rw [write] at wy; cases wy
  have action : rebackPath src raw force=.ok out := by rw [real,source_bind,election]; exact write
  refine ⟨out,action,clear,pool,?_⟩
  intro mode old original next active source oldOrigin picked projectedOrigin p low high
  have length : out.size = sizeOfPlan g src raw := sz
  have fw := selected_eq cells (by rw [length]; exact header) (by rw [length]; exact identified) mode
  change world out mode = selected q out.size mode at fw
  rw [length,picked] at fw
  have oa := at_origin oldOrigin p low high
  have na := at_origin projectedOrigin p low high
  rw [←length] at na
  have within : p < src.size := by omega
  have same := copied p low high
  simp only [getElem?_pos src p within] at same
  refine ⟨src[p],?_,?_⟩
  · simp [observed,source,oa,bind,Except.bind,getElem?_pos src p within]
    rfl
  · simp [observed,fw,na,bind,Except.bind,same]
    rfl
end Reback
