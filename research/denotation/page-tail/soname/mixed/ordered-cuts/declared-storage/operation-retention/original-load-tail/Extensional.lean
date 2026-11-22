import Point
import Actual
open Patchelf.Elf Patchelf.Elf.ClassView
namespace LoadTail
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def within (s : Span) (x : Nat) : Prop := s.pos ≤ x ∧ x < s.pos+s.len

theorem one_iff (srcOk : objectPayload v src ls s = .ok p)
    (outOk : objectPayload w out rs s = .ok q) :
    (p == q) = true ↔ AgreeOn (within s) (point src ls) (point out rs) := by
  rw [ObjectBlocks.actual_equality srcOk outOk]
  constructor
  · intro ⟨_,same⟩ x ⟨lo,hi⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    have bound : i < s.len := by omega
    exact ⟨_, (ObjectBlocks.actual_reads srcOk bound).symm,
      ((same i bound).symm.trans (ObjectBlocks.actual_reads srcOk bound).symm)⟩
  · intro h
    refine ⟨rfl, fun i hi => ?_⟩
    have ⟨k,a,b⟩ := h (s.pos+i) ⟨by omega,by omega⟩
    exact a.trans b.symm

private theorem cons_ok {f : α → Except String β}
    (h : (s::ss).mapM f = .ok r) :
    ∃ b bs, f s = .ok b ∧ ss.mapM f = .ok bs ∧ r = b::bs := by
  rw [List.mapM_cons] at h
  cases x : f s <;> cases y : ss.mapM f <;>
    simp_all [bind,Except.bind,pure,Except.pure]

theorem list_iff {ss : List Span} (srcOk : ss.mapM (objectPayload v src ls · 4096) = .ok a)
    (outOk : ss.mapM (objectPayload w out rs · 4096) = .ok b) :
    (a == b) = true ↔ ∀ s ∈ ss, AgreeOn (within s) (point src ls) (point out rs) := by
  induction ss generalizing a b with
  | nil => simp_all
  | cons s ss ih =>
    obtain ⟨x,xs,hx,hxs,rfl⟩ := cons_ok srcOk
    obtain ⟨y,ys,hy,hys,rfl⟩ := cons_ok outOk
    simp only [beq_iff_eq,List.cons.injEq,List.forall_mem_cons]
    simpa only [beq_iff_eq] using and_congr (one_iff hx hy) (ih hxs hys)

/-- For the actual elected 4 KiB worlds, successful interval comparison
    is exactly acquisition on both files and equal defined bytes at every
    original suffix address. The two PHT origins may be different. -/
theorem elected_iff (read : view src = .ok v)
    (source : world src mode 4096 = .ok (v,ls,leftPht))
    (target : world out mode 4096 = .ok (w,rs,rightPht)) :
    agrees src out mode 4096 = .ok true ↔
      (∃ a, observe src (intervals v src) mode 4096 = .ok a) ∧
      (∃ b, observe out (intervals v src) mode 4096 = .ok b) ∧
      ∀ s ∈ intervals v src, AgreeOn (within s) (point src ls) (point out rs) := by
  unfold agrees observe
  simp only [read,source,target,bind,Except.bind]
  cases h : (intervals v src).mapM (objectPayload v src ls · 4096) <;>
    cases j : (intervals v src).mapM (objectPayload w out rs · 4096) <;>
    simp only [pure,Except.pure,Except.ok.injEq,reduceCtorEq,exists_false,exists_eq',
      true_and,false_and,and_false]
  exact list_iff h j

end LoadTail
