import Agree
import Inclusion
import OldPlacement
open Editor Header Dynamic
namespace LengthPlacement

/-- One layout serves every former nine-row admission and every payload of the admitted length. -/
theorem includesNine (src : ByteArray) (n : Nat) (ps ss : Array Entry) (md : List Area)
    (s : MemorySupport) (rs : List Area) (old : PngPlacement.Permission src n ps ss md s rs)
    (accepted : PngPlacement.resource src n ps ss md s rs = some ⟨old⟩) :
    ∃ q, resource src n ps ss md s rs = some q ∧ ∀ body : ByteArray, body.size = n →
      (q.layout.pos,q.layout.va,q.layout.writes src.size body) = (524904,524904,PngPlacement.assignment src body) := by
  have bounds : ∀ a ∈ rs, a.stop ≤ src.size := by
    unfold PngPlacement.resource at accepted
    split at accepted
    · rename_i h
      obtain ⟨_,_,_,_,_,_,_,_,fitted,_⟩ := h
      exact fun a ha => of_decide_eq_true (List.all_eq_true.mp fitted a ha)
    · contradiction
  have same := fun body => agrees src body ps ss md s rs 4 none (some 4) false false
  let sample : ByteArray := ⟨Array.replicate n 0⟩
  have len : sample.size = n := by simp [sample,ByteArray.size]
  have existsQ := ofExisting src sample ps ss md s rs _ _ _ bounds
    ((same sample).trans (old.choice sample len)) (old.firstWrites sample)
  rw [len] at existsQ
  obtain ⟨q,hq,_⟩ := existsQ
  refine ⟨q,hq,fun body hb => Except.ok.inj (ε := String) ?_⟩
  exact (q.choice body hb).symm.trans ((same body).trans (old.choice body hb))
end LengthPlacement
