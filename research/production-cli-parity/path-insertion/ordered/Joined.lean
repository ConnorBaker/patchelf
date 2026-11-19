import Ordered
import PoolRead

namespace Patchelf.Research.ClassWrites
open Elf ClassView ProductionInsertion

private theorem slot_bounds (s : Schema) (k : Slot) (base : Nat) :
    let span := s.locate k base
    base ≤ span.pos ∧ span.pos+span.len ≤ base+s.size := by
  induction s generalizing base with
  | nil => simp [Schema.locate,Schema.size]
  | cons r tail ih =>
    rcases r with ⟨label,w⟩
    by_cases hit : (label == k) = true
    · simp [Schema.locate,Schema.size,hit]
    · have ends := ih (base+w)
      simp only [Schema.locate,hit,Bool.false_eq_true,if_false,Schema.size,List.map_cons,List.sum_cons] at *
      omega

/-- Numeric PHT interpretation derived from the real owner's grouped writes.
    Other rows' values follow from their actual raw wire support. -/
theorem owner_fields (v : View) (src : ByteArray) (owner : Fin v.segments.size) (n : Nat)
    (fit : ∀ e ∈ [(Slot.fileSize,n),(.memorySize,n)], Fits v.format.program (v.phBase owner) src.size e.1 e.2) :
    let group := v.format.putFields src v.format.program (v.phBase owner) [(.fileSize,n),(.memorySize,n)]
    let plan := fun (i : Nat) (k : Slot) =>
      if i = owner.val ∧ (k = .fileSize ∨ k = .memorySize) then n
      else v.format.field src v.format.program (v.phBase i) k
    ∃ out, group = .ok out ∧ out.size = src.size ∧
      ∀ i : Fin v.segments.size, v.format.field out v.format.program (v.phBase i) = plan i := by
  intro stage plan
  obtain ⟨out,w,sz,all⟩ := group v.format src v.format.program (v.phBase owner) _ fit
  refine ⟨out,w,sz,?_⟩
  intro i
  funext slot
  by_cases ownerRow : i.val = owner.val
  · have same : i = owner := Fin.ext ownerRow
    subst i
    rw [all]
    simp only [plan,List.foldl_cons,List.foldl_nil,true_and]
    by_cases a : slot = .fileSize <;> by_cases b : slot = .memorySize <;> simp [a,b]
  · simp only [plan,ownerRow,false_and,if_false]
    unfold Format.field
    apply read_frame
    intro j hj
    apply group_frame _ _ _ _ _ fit w
    intro e _
    have q := slot_bounds v.format.program slot (v.phBase i)
    have a := slot_bounds v.format.program e.1 (v.phBase owner)
    by_cases lt : i.val < owner.val
    · have bounds := Nat.mul_le_mul_right v.format.program.size (show i.val+1 ≤ owner.val from lt)
      simp only [Nat.add_mul,Nat.one_mul] at bounds
      unfold View.phBase at q a hj ⊢
      omega
    · have bounds := Nat.mul_le_mul_right v.format.program.size (show owner.val+1 ≤ i.val by omega)
      simp only [Nat.add_mul,Nat.one_mul] at bounds
      unfold View.phBase at q a hj ⊢
      omega

/-- The actual LOAD-size group derives the new file-backed election from the
    *preceding* bytes, for every ELF class and byte order. The final copy
    preserves this complete mapping. The other writes intervening in the full
    class writer still require a frame. -/
theorem owner_pool_read (v : View) (src payload : ByteArray) (owner : Fin v.segments.size)
    (n off va : Nat)
    (fit : ∀ e ∈ [(Slot.fileSize,n),(.memorySize,n)], Fits v.format.program (v.phBase owner) src.size e.1 e.2)
    (room : off+payload.size ≤ src.size)
    (prior : v.pht.pos+v.segments.size*v.format.program.size ≤ off)
    (geometry : SoleMapping (fun i k =>
      if i = owner.val ∧ (k = .fileSize ∨ k = .memorySize) then n
      else v.format.field src v.format.program (v.phBase i) k)
      v.segments.size src.size va ⟨off,payload.size⟩ owner) :
    ∃ mid, v.format.putFields src v.format.program (v.phBase owner) [(.fileSize,n),(.memorySize,n)] = .ok mid ∧
      v.backing mid va payload.size = .ok ⟨off,payload.size⟩ ∧
      (do let final := copyPool payload mid off
          let pool ← v.backing final va payload.size
          return pool.bytes final) = (.ok payload : Except String _) := by
  obtain ⟨mid,w,sz,reads⟩ := owner_fields v src owner n fit
  have mapping : SoleMapping (fun i => v.format.field mid v.format.program (v.phBase i))
      v.segments.size mid.size va ⟨off,payload.size⟩ owner := by
    refine ⟨geometry.nonempty,sz ▸ geometry.inside,?_,?_,?_,?_,?_⟩
    · rw [reads owner]; exact geometry.kind
    · rw [reads owner]; exact geometry.starts
    · rw [reads owner]; exact geometry.ends
    · rw [reads owner]; exact geometry.origin
    · intro i hi; rw [reads i]; exact geometry.others i hi
  have backing := selected_mapping _ _ _ _ _ mapping
  refine ⟨mid,w,backing,?_⟩
  dsimp only
  rw [backing_after_copy _ _ _ _ _ _ (sz ▸ room) prior,backing]
  exact congrArg Except.ok (copied_pool _ _ _ (by omega))
