import Cursor
import FastOrigin
open Patchelf Elf ClassView
namespace ObjectBlocks

theorem cell_keeps {ls : List LoadPages} {s : Span} {src : ByteArray} (k : Nat × Nat)
    (mem : k ∈ (EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1))
    (i : Nat) (z x : UInt8)
    (good : Seen src ls s i z ∨ k.1 ≤ s.pos+i ∧ s.pos+i < k.2 ∧ ¬Seen src ls s i 0)
    (out : cell ls s src (atByte s.len i) k mem z = .ok x) : Seen src ls s i x := by
  rcases k with ⟨a,b⟩
  dsimp only at good
  unfold cell at out
  dsimp only at out
  by_cases e : (a == b) = true
  · simp only [e,if_true] at out
    injection out with eq
    subst x
    exact good.resolve_right (by simp only [beq_iff_eq] at e; omega)
  · rw [if_neg e] at out
    cases f : initialByte ls a with
    | missing => rw [f] at out; contradiction
    | zero =>
      rw [f] at out
      injection out with eq
      subst x
      apply good.resolve_right
      rintro ⟨lo,hi,nz⟩
      apply nz
      unfold Seen LoadedFrame.readByte
      rw [EffectiveCell.offsetZero mem f lo hi]
      rfl
    | file off =>
      rw [f] at out
      by_cases bound : off+(b-a) ≤ Layout.roundUp src.size 4096
      · apply paint_keeps mem f bound i z x good
        simpa only [need,bound,decide_true,if_true,pure_bind] using out
      · simp only [need,bound,decide_false,Bool.false_eq_true,if_false] at out
        contradiction

theorem interpreted (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) (hi : i < s.len)
    (out : traverse v src ls s (atByte s.len i) = .ok x) : Seen src ls s i x := by
  have finish (ok : visit ((EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1)) 0
      (cell ls s src (atByte s.len i)) = .ok x) : Seen src ls s i x := by
    apply attains_list _ _ (Seen src ls s i) _ 0 x _ ok
    · exact fun k mem old new read prior => cell_keeps k mem i old new (.inl prior) read
    · by_cases already : Seen src ls s i 0
      · exact .inl already
      · obtain ⟨a,b,m,lo,lt⟩ := EffectiveCell.covers ls s (by omega : s.pos ≤ s.pos+i) (by omega)
        exact .inr ⟨(a,b),m,fun old new => cell_keeps (a,b) m i old new (.inr ⟨lo,lt,already⟩)⟩
  unfold traverse need at out
  dsimp only at out
  split at out
  · simp only [pure_bind] at out
    split at out
    · rename_i l selected
      split at out
      · rename_i cover
        injection out with eq
        subst x
        unfold Seen LoadedFrame.readByte initialOffset
        rw [FastOrigin.covering selected cover hi]
        rfl
      · exact finish out
    · exact finish out
  · contradiction

theorem reads (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) (hi : i < s.len)
    {payload : {m : Std.ExtHashMap Nat ByteArray // Normal (s.len,m)}}
    (out : traverse v src ls s (blockConsumer s.len) = .ok payload) :
    .ok ((value (s.len,payload.val) i).getD 0) = LoadedFrame.readByte src ls (s.pos+i) := by
  apply interpreted v src ls s hi
  rw [←projected v src ls s i hi,out]
  rfl

theorem some_value {p : Payload} (normal : Normal p) (inside : i < p.1) :
    value p i = some ((value p i).getD 0) := by
  have j : i%4096 < (block p (i/4096)).size := by rw [block_size normal]; unfold width; omega
  simp [value,getElem?_pos (block p (i/4096)) (i%4096) j]

theorem retained (v w : View) (src dst : ByteArray) (ls rs : List LoadPages) (s t : Span)
    {a : {m : Std.ExtHashMap Nat ByteArray // Normal (s.len,m)}}
    {b : {m : Std.ExtHashMap Nat ByteArray // Normal (t.len,m)}}
    (before : traverse v src ls s (blockConsumer s.len) = .ok a)
    (after : traverse w dst rs t (blockConsumer t.len) = .ok b) :
    (((s.len,a.val) : Payload) == (t.len,b.val)) = true ↔ s.len = t.len ∧ ∀ i < s.len,
      LoadedFrame.readByte src ls (s.pos+i) = LoadedFrame.readByte dst rs (t.pos+i) := by
  rw [eq_iff _ _ a.property b.property]
  apply and_congr_right
  intro length
  change s.len = t.len at length
  apply forall_congr'; intro i
  apply forall_congr'; intro inside
  have other : i < t.len := length ▸ inside
  rw [←reads _ _ _ _ inside before,←reads _ _ _ _ other after,Except.ok.injEq]
  exact ⟨fun same => congrArg (·.getD 0) same,fun same =>
    (some_value a.property inside).trans ((congrArg some same).trans (some_value b.property other).symm)⟩
end ObjectBlocks
