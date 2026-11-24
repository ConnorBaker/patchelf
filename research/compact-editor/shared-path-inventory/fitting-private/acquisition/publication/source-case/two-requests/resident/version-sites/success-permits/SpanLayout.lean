import SpanChain
open Editor Header Versions Acquisition VersionOptic
namespace VersionPermission
set_option linter.unusedSimpArgs false

private theorem common (x : Seen γ) (p : γ → Seen α) (q : γ → Seen β) (F : α → β) (C : α → Bool)
    (each : ∀ y, q y = scored F C (p y)) :
    next x q = scored F C (next x p) := by
  cases x with
  | none => rfl
  | some z =>
    obtain ⟨b,y⟩ := z
    simp only [next,Option.bind_some,each]
    cases p y with
    | none => rfl
    | some z => obtain ⟨a,v⟩ := z; simp [weight,scored,Bool.and_assoc]

theorem fieldSeen (b : ByteArray) (t : Area → Bool) (f : Format) (off : Nat) (fits : off+4 ≤ b.size) :
    inspect b t (field f off 4) = some (t ⟨off,4⟩,numeric f ((⟨off,4⟩ : Area).bytes b)) := by
  have spans : (field f off 4).run.spans b = [⟨off,4⟩] := by
    change ⟨off,4⟩ :: (liftExcept (f.read ((⟨off,4⟩ : Area).bytes b) 0 4) : Reading Nat).run.spans b = _
    cases f.read ((⟨off,4⟩ : Area).bytes b) 0 4 <;> rfl
  simp [inspect,fieldValue _ _ _ fits,spans,Except.toOption]

def value (b : ByteArray) (f : Format) (off : Nat) := numeric f ((⟨off,4⟩ : Area).bytes b)
def has (t : Area → Bool) (s : Named Unit) := t ⟨s.2.1,4⟩

theorem interleaved (b : ByteArray) (t : Area → Bool) (f : Format) (pos size count : Nat) (definition : Bool) :
    inspect b t (layout (fun off => field f off 4) f b.size pos size count definition) =
      scored (List.map (valueAt (value b f))) (List.all · (has t)) (inspect b t (sites f b.size pos size count definition)) := by
  unfold sites layout
  by_cases bad : pos+size > b.size
  · simp only [bad,ite_true,bindSeen,throwSeen]; rfl
  · simp only [bad,ite_false]
    apply chain
    intro base lim room bound
    simp only [bindSeen]
    apply common; intro rev
    split
    · simp only [bindSeen]
      apply common; intro n
      apply common; intro aux
      let head := if definition then 20 else 16
      by_cases overlaps : aux < head
      · simp only [show (if definition then 20 else 16) = head from rfl,overlaps,ite_true,bindSeen,throwSeen]; rfl
      · simp only [show (if definition then 20 else 16) = head from rfl,overlaps,ite_false]
        let auxGet {α : Type} (g : Nat → Reading α) (a _ : Nat) : Reading (List (Named α)) := do
          let off := if definition then a else a+8
          return [(false,off,← g off)]
        let w := if definition then 8 else 16
        have body := chain b t f (base+aux) lim n w (valueAt (value b f)) (has t)
          (auxGet (fun _ => pure ())) (auxGet (fun off => field f off 4)) (by
            intro a l body last
            have fits : (if definition then a else a+8)+4 ≤ b.size := by
              dsimp [w] at body; cases definition <;> simp_all <;> omega
            simp only [auxGet,bindSeen,fieldSeen _ _ _ _ fits,pureSeen]
            simp [next,weight,scored,has,valueAt,value])
        simp only [bindSeen]
        rw [body]
        cases h : inspect b t (Versions.chain f (base+aux) lim n w (auxGet (fun _ => pure ()))) with
        | none => rfl
        | some os =>
          obtain ⟨u,ss⟩ := os
          cases definition with
          | true => simp [next,weight,scored,pureSeen]
          | false =>
            have fits : base+4+4 ≤ b.size := by simp at room; omega
            simp [next,weight,scored,bindSeen,fieldSeen _ _ _ _ fits,has,value,valueAt,
              Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
    · rfl
end VersionPermission
