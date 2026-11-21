import ReadPiece
import Attains
import ByteFrame
open Patchelf Elf ClassView
namespace ObjectBlocks
theorem paint_one {s : Span} (src : ByteArray) (off : Nat)
    (ha : s.pos ≤ a ∧ a ≤ s.pos+s.len) (hb : s.pos ≤ b ∧ b ≤ s.pos+s.len) (i : Nat) (old : UInt8) :
    paint s src off ha hb (atByte s.len i) old =
      let first := a-s.pos
      let stop := first+min (b-a) (src.size-off)
      visit [first/4096:(stop+4095)/4096] old (fun k _ z => .ok (one src off first stop k i z)) := by
  simp only [paint,visit,Std.Legacy.Range.forIn'_eq_forIn'_range']
  apply List.forIn'_congr rfl rfl
  intro k hk prior
  dsimp only [Id.run,one,part]
  split <;> rfl

def Seen (src : ByteArray) (ls : List LoadPages) (s : Span) (i : Nat) (x : UInt8) :=
  .ok x = LoadedFrame.readByte src ls (s.pos+i)

theorem file_seen {src : ByteArray} {ls : List LoadPages} {s : Span}
    (mem : (a,b) ∈ (EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1))
    (file : initialByte ls a = .file off) (bound : off+(b-a) ≤ Layout.roundUp src.size 4096)
    (lo : a ≤ s.pos+i) (hi : s.pos+i < b) :
    Seen src ls s i (src[off+(i-(a-s.pos))]?.getD 0) := by
  have ⟨ha,_⟩ := EffectiveCell.members (List.of_mem_zip mem).1
  have elected := EffectiveCell.offsetFile mem file lo hi bound
  unfold Seen LoadedFrame.readByte
  rw [elected]
  dsimp only [Bind.bind,Except.bind]
  split
  · congr 1
    simp only [Option.bind_some]
    have index : s.pos+i-a = i-(a-s.pos) := by omega
    rw [index]
  · rename_i outside
    have index : s.pos+i-a = i-(a-s.pos) := by omega
    simp only [index] at outside
    rw [getElem?_neg src (off+(i-(a-s.pos))) outside]
    rfl

theorem paint_keeps {src : ByteArray} {ls : List LoadPages} {s : Span}
    (mem : (a,b) ∈ (EffectiveCell.cuts ls s).zip ((EffectiveCell.cuts ls s).drop 1))
    (file : initialByte ls a = .file off) (bound : off+(b-a) ≤ Layout.roundUp src.size 4096)
    (i : Nat) (z x : UInt8) (good : Seen src ls s i z ∨
      a ≤ s.pos+i ∧ s.pos+i < b ∧ ¬Seen src ls s i 0)
    (painted : paint s src off (EffectiveCell.members (List.of_mem_zip mem).1)
      (EffectiveCell.members (List.mem_of_mem_drop (List.of_mem_zip mem).2))
      (atByte s.len i) z = .ok x) : Seen src ls s i x := by
  let first := a-s.pos
  let stop := first+min (b-a) (src.size-off)
  have ha := EffectiveCell.members (List.of_mem_zip mem).1
  rw [paint_one] at painted
  apply attains_range (first/4096) ((stop+4095)/4096) _ (Seen src ls s i) _ z x _ painted
  · intro k hk before after result prev
    injection result with afterEq
    subst after
    rcases one_outputs src off first stop k i before with old | ⟨lo,hi,read⟩
    · rw [old]; exact prev
    · rw [read]
      apply file_seen mem file bound
      · dsimp [first] at lo; omega
      · dsimp [stop,first] at hi; omega
  · rcases good with done | ⟨lo,hi,nonzero⟩
    · exact .inl done
    · have read := file_seen (src := src) mem file bound lo hi
      have nz : (src[off+(i-first)]?).getD 0 ≠ 0 := fun e => nonzero (e ▸ read)
      have ltFile : off+(i-first) < src.size := by
        apply Decidable.byContradiction
        intro bad
        simp [getElem?_neg src (off+(i-first)) bad] at nz
      have l : first ≤ i := by dsimp [first]; omega
      have r : i < stop := by dsimp [stop,first] at *; omega
      refine .inr ⟨i/4096, ⟨by change first/4096 ≤ i/4096; omega,
        by change i/4096 < (stop+4095)/4096; omega, by change (i/4096-first/4096)%1 = 0; omega⟩, ?_⟩
      intro before after out
      injection out with eq
      subst after
      rwa [one_forces src off first stop i before l r nz]

end ObjectBlocks
