import WireFrame
namespace Patchelf.Research.NeedStable
open Elf Elf.Decode

private theorem chain_values (read : Nat → α) (next : α → UInt32) (pos fuel : Nat) :
    Along (fun a => (next a).toNat) (fun i a => a = read i) pos (decodeChain read next pos fuel).toList := by
  suffices h : ∀ acc : Array α, ∃ xs, (decodeChainLoop read next pos fuel acc).toList = acc.toList ++ xs ∧
      Along (fun a => (next a).toNat) (fun i a => a = read i) pos xs by
    obtain ⟨xs,eq,ok⟩ := h #[]
    simpa [decodeChain,eq] using ok
  induction fuel generalizing pos with
  | zero => intro acc; exact ⟨[],by simp [decodeChainLoop],trivial⟩
  | succ n ih =>
    intro acc
    let a := read pos
    by_cases h : next a = 0
    · exact ⟨[a],by simp [decodeChainLoop,a] at h ⊢; simp [h],rfl,trivial⟩
    · obtain ⟨xs,eq,ok⟩ := ih (pos+(next a).toNat) (acc.push a)
      refine ⟨a::xs,?_,rfl,ok⟩
      simpa [decodeChainLoop,show next (read pos) ≠ 0 from h,a] using eq

private theorem along_zip (next : α → Nat) (i : Nat) (xs : List α)
    {P Q R : Nat → α → Prop} (a : Along next P i xs) (b : Along next Q i xs)
    (f : ∀ j x, P j x → Q j x → R j x) : Along next R i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih => exact ⟨f i x a.1 b.1,ih _ a.2 b.2⟩

def Bounded (src : ByteArray) (headers : Array Verneed) := Along (fun (v : Verneed) => v.vn_next.toNat)
  (fun pos v => pos+16 ≤ src.size ∧ Along (fun (a : Vernaux) => a.vna_next.toNat)
    (fun i _ => i+16 ≤ src.size) (pos+v.vn_aux.toNat) v.aux.toList) 0 headers.toList

theorem decoded_windows (src : ByteArray) (fuel : Nat)
    (fit : Bounded src (decodeVerneedChain src 0 fuel)) :
    HeadersAt src 0 (decodeVerneedChain src 0 fuel).toList := by
  apply along_zip _ _ _ (chain_values (decodeVerneed src) (·.vn_next) 0 fuel) fit
  intro i v eq bounded
  subst v
  refine ⟨bounded.1,header_bytes _ _ bounded.1,?_⟩
  let v := decodeVerneed src i
  apply along_zip _ _ _ (chain_values (decodeVernaux src) (·.vna_next) (i+v.vn_aux.toNat) v.vn_cnt.toNat) bounded.2
  intro j a eq fit
  exact ⟨fit,eq ▸ Vernaux_write_decodeVernaux_extract src j fit⟩

theorem decoded_identity (src : ByteArray) (fuel : Nat)
    (fit : Bounded src (decodeVerneedChain src 0 fuel)) :
    Adapter.writeVerneedInto ⟨decodeVerneedChain src 0 fuel⟩ src = src := by
  exact writeInto_fixed _ _ (decoded_windows src fuel fit)
end Patchelf.Research.NeedStable
#print axioms Patchelf.Research.NeedStable.decoded_identity
