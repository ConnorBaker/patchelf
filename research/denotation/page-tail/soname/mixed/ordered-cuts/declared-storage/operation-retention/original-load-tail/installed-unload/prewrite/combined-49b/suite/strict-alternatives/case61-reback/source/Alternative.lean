import Fresh
import Intervals
import Original
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback

def fixed (g : Geometry) (src : ByteArray) (s : Span) (p : Nat) : Bool :=
  s.pos ≤ p && p < s.pos+s.len && p < src.size &&
    !(g.pool.file.pos+g.index ≤ p && p < g.pool.file.pos+g.index+g.old.size+1)
def originalBytes (g : Geometry) (src : ByteArray) (s : Span) : Demands :=
  fun i => if fixed g src s i then src[i]? else none
def keep (g : Geometry) (src raw : ByteArray) (force : Bool) (s : Span) :=
  writeWith src raw force g () (license (originalBytes g src s) g.v.format (sizeOfPlan g src raw))
def permits (g : Geometry) (src : ByteArray) (s : Span) (p : Nat) : Option Nat → Option Nat → Bool
  | none,none => true
  | some a,some b => (a == p && b == p+g.shift) || (a == b && fixed g src s a)
  | _,_ => false

theorem fixedValues (room : Room g src) (raw : ByteArray) (force : Bool) (s : Span)
    (license : keep g src raw force s = .ok ()) :
    ∃ out, writeWith src raw force g (seed g src raw) g.v.format.put = .ok out ∧
      ∀ i, fixed g src s i = true → out[i]? = src[i]? := by
  have base : Meets (originalBytes g src s) (seed g src raw) := by
    intro i byte hit
    unfold originalBytes at hit
    split at hit <;> rename_i good
    · simp only [fixed,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at good
      rw [byte_seed room raw,seedByte,if_pos good.1.2,if_neg (by simpa using good.2)]
      exact hit
    · contradiction
  obtain ⟨out,write,_,reads⟩ := materialize src raw force g _ _ (seedSize room raw) base license
  refine ⟨out,write,?_⟩
  intro i h
  have valid : i < src.size := by simp only [fixed,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1.2
  rw [getElem?_pos src i valid]
  apply reads
  simp only [originalBytes,h,if_true,getElem?_pos src i valid]

def transport (old next : List LoadPages) (g : Geometry) (src : ByteArray)
    (size lo hi : Nat) (s : Span) :=
  (List.range (hi-lo)).all fun j => ((do
    let a ← initialOffset old src.size (address g (lo+j))
    let b ← initialOffset next size (address g (lo+j))
    return permits g src s (lo+j) a b).toOption == some true)

theorem acceptedAt {old next g src size lo hi s} (h : transport old next g src size lo hi s=true)
    (p : Nat) (low : lo ≤ p) (high : p < hi) :
    ∃ a b, initialOffset old src.size (address g p) = .ok a ∧
      initialOffset next size (address g p) = .ok b ∧ permits g src s p a b = true := by
  simp only [transport,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have eq := h (p-lo) (by omega)
  rw [show lo+(p-lo)=p by omega] at eq
  cases oa : initialOffset old src.size (address g p) <;>
    cases nb : initialOffset next size (address g p) <;> simp_all [bind,Except.bind,Except.toOption,pure,Except.pure]
theorem valueLaw (src raw : ByteArray) (g : Geometry) (force : Bool) (q : Demands) (lo hi : Nat) (s : Span)
    (election : fromSource src raw pure = .ok g) (room : Room g src) (first : g.load.pos ≤ lo) (last : hi ≤ src.size)
    (fields : rights g src raw force lo hi=.ok ()) (fixedFields : keep g src raw force s=.ok ())
    (previewed : shadow g src raw force=.ok q) (large : 64 ≤ sizeOfPlan g src raw)
    (ident : identify (slice q (sizeOfPlan g src raw) 0 64)=.ok f) :
    ∃ out, rebackPath src raw force=.ok out ∧
      (∀ i, i < g.old.size+1 → out[g.pool.file.pos+g.index+i]? = some 0) ∧
      (∀ i, i < (livePool g src raw).size → out[src.size+g.shift+i]? = (livePool g src raw)[i]?) ∧
      ∀ mode old original next active, world src mode=.ok (old,original) →
        selected q (sizeOfPlan g src raw) mode=.ok (next,active) →
        transport old next g src (sizeOfPlan g src raw) lo hi s=true →
        ∀ p, lo ≤ p → p < hi → ∃ a b value, observed src mode (address g p)=.ok (a,value) ∧
          observed out mode (address g p)=.ok (b,value) := by
  obtain ⟨out,write,sz,cells⟩ := shadow_exact room raw force q previewed
  obtain ⟨y,wy,_,copy,clear,pool⟩ := effects g src raw force room lo hi first last fields
  rw [write] at wy; cases wy
  obtain ⟨z,wz,stable⟩ := fixedValues room raw force s fixedFields
  rw [write] at wz; cases wz
  have length : out.size = sizeOfPlan g src raw := sz
  have action : rebackPath src raw force=.ok out := by rw [real,source_bind,election]; exact write
  refine ⟨out,action,clear,pool,?_⟩
  intro mode old original next active ow sw pairs p low high
  have fw := selected_eq cells (by rw [length]; exact large) (by rw [length]; exact ident) mode
  change world out mode = selected q out.size mode at fw
  rw [length,sw] at fw
  obtain ⟨a,b,oa,nb,yes⟩ := acceptedAt pairs p low high
  rw [←length] at nb
  refine ⟨a,b,((a.bind (src[·]?)).getD 0),?_,?_⟩
  · simp [observed,ow,oa,bind,Except.bind]; rfl
  · have agree : (b.bind (out[·]?)).getD 0 = (a.bind (src[·]?)).getD 0 := by
      cases a <;> cases b <;> simp [permits] at yes ⊢
      rcases yes with ⟨rfl,rfl⟩ | ⟨rfl,kept⟩
      · rw [copy _ low high]
      · rw [stable _ kept]
    simp [observed,fw,nb,bind,Except.bind,agree]
    rfl
end Reback
