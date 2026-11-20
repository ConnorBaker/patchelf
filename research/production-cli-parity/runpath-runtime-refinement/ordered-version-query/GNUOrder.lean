import OrderedQuery
import MappedWord
import Role
namespace Patchelf.Research.OrderedQuery
open Patchelf.Elf ClassView

private theorem words_agree (read : Nat → Except String Nat) (value : Nat → Nat)
    (hash fuel start : Nat) (agree : ∀ i, start ≤ i → i < start+fuel → read i = .ok (value i)) :
    gnuWords read hash fuel start = .ok (Id.run (gnuWords (m := Id) value hash fuel start)) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    simp only [gnuWords,agree start (by omega) (by omega),Bind.bind,Except.bind,
      Pure.pure,Except.pure,Id.run]
    split
    · rfl
    · rw [ih (start+1) (fun i a b => agree i (by omega) (by omega))]
      rfl

/-- Replaying the candidate walk on original individually mapped cells returns the exact
ordered hash hits, including the stopping marker, of its actual acquired whole chain. -/
theorem gnu_mapped_order {v : View} (large : v.runtimeBytes (some ls) bs base (4*n) = .ok data)
    (low start width hash : Nat) (lo : low ≤ start) (hi : start+width ≤ low+n) :
    gnuWords (m := Except String) (fun i => (fun word => (Format.mk false false).read word 0 4) <$>
      v.runtimeBytes (some ls) bs (base+4*(i-low)) 4) hash width start =
      .ok (gnuWalk data low hash width start) := by
  apply words_agree
  intro i a b
  obtain ⟨w,r,eq⟩ := MappedWord.mapped_word_exists (Format.mk false false) large
    (show i-low<n by omega)
  rw [r]
  change Except.ok _ = Except.ok _
  exact congrArg Except.ok eq.symm

/-- Replay the elected GNU bucket against individual actual mapped chain words, with
the same bloom and per-name hash decision used by the public observation. -/
theorem gnu_candidates_source {v : View} (large : v.runtimeBytes (some ls) bs base (4*n) = .ok data)
    (name bloom heads : ByteArray) (shift low : Nat) :
    let f := Format.mk false false
    let h := (gnuHash name).toNat
    let word := f.read bloom (4*((h/32) % (bloom.size/4))) 4
    let head := f.read heads (4*(h % (heads.size/4))) 4
    (if head < low || !word.testBit (h%32) || !word.testBit ((h >>> shift)%32) then .ok []
     else gnuWords (m := Except String) (fun i => (fun b => f.read b 0 4) <$>
       v.runtimeBytes (some ls) bs (base+4*(i-low)) 4) h (n-(head-low)) head)
      = .ok (candidates name (.gnu shift low bloom heads data)) := by
  intro f h word head
  have width := SourceRole.read_width v bs ls base (4*n) data large
  change _ = @Except.ok String (List Nat) (if head < low || !word.testBit (h%32) || !word.testBit ((h >>> shift)%32)
    then [] else gnuWalk data low h (data.size/4-(head-low)) head)
  rw [width,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  by_cases guard : (head < low || !word.testBit (h%32) || !word.testBit ((h >>> shift)%32)) = true
  · simp only [guard,if_true]
  · simp only [guard]
    have lo : low ≤ head := by
      by_cases bad : head < low
      · simp [bad] at guard
      · omega
    by_cases upper : head ≤ low+n
    · apply gnu_mapped_order large low head (n-(head-low)) h lo (by omega)
    · have zero : n-(head-low) = 0 := by omega
      rw [zero]
      rfl

end Patchelf.Research.OrderedQuery
