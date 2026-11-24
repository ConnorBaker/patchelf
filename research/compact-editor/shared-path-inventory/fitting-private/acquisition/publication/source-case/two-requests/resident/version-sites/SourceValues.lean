import Evaluation
import Local
import View
open Editor Header Versions Acquisition
namespace VersionOptic

def originalValues (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (definition : Bool) : Except String (List (Named Nat)) := do
  let ss ← (sites f src.size p size n definition).run.run src
  ss.mapM fun s => do
    let bytes := Fit.projected src ws ⟨0,src.size⟩ s.2.1 4
    return (s.1,s.2.1,← f.read bytes 0 4)

private theorem runMap (b : ByteArray) (ss : List α) (g : α → Reading β) :
    eval b (ss.mapM g) = ss.mapM (fun s => eval b (g s)) := by
  have loop (xs : List α) (acc : List β) :
      eval b (List.mapM.loop g xs acc) = List.mapM.loop (fun s => eval b (g s)) xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.mapM.loop,evalBind]
      cases eval b (g x) with
      | error => rfl
      | ok y => exact ih (y::acc)
  exact loop ss []

private theorem fieldRun (b : ByteArray) (f : Format) (off : Nat) :
    eval b (field f off 4) = f.read ((⟨off,4⟩ : Area).bytes b) 0 4 := by
  unfold field; rw [evalBind]
  change eval b (liftExcept _) = _
  cases f.read ((⟨off,4⟩ : Area).bytes b) 0 4 <;> rfl

/-- An in-file ordered assignment can change the elected numeric names. Replaying
    just the original structural observations determines every offset and error. -/
theorem sourceValues (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (definition : Bool)
    (fits : ∀ w ∈ ws, w.1+w.2.size ≤ src.size)
    (safe : Fit.Local.permits (sites f src.size p size n definition).run src ws = true) :
    let out := emit src ws
    (wordQuery f out.size p size n definition).run.run out = originalValues src ws f p size n definition := by
  have sameSize (b : ByteArray) (writes : Writes) (h : ∀ w ∈ writes, w.1+w.2.size ≤ b.size) :
      (emit b writes).size = b.size := by
    induction writes generalizing b with
    | nil => rfl
    | cons w tail ih =>
      obtain ⟨off,raw⟩ := w
      let next := raw.copySlice 0 b off raw.size
      have room := h _ List.mem_cons_self
      have unchanged : next.size = b.size := by
        simp [next,ByteArray.copySlice_eq_append,ByteArray.size_extract] at *; omega
      change (emit next tail).size = _
      exact (ih next (by intro x hx; rw [unchanged]; exact h _ (List.mem_cons_of_mem _ hx))).trans unchanged
  have sz := sameSize src ws fits
  have bytes (off : Nat) : (⟨off,4⟩ : Area).bytes (emit src ws) = Fit.projected src ws ⟨0,src.size⟩ off 4 := by
    have window := Fit.window src ws ⟨0,src.size⟩ off 4 (by simp [Area.stop])
    simpa only [Area.bytes,Area.stop,Nat.zero_add,←sz,ByteArray.extract_zero_size] using window
  change eval _ (wordQuery _ _ _ _ _ _) = _
  simp only [sz,wordQuery,evalBind,originalValues]
  change ((sites f src.size p size n definition).run.run (emit src ws) >>= _) = _
  rw [Fit.Local.same _ _ _ safe]
  cases eq : (sites f src.size p size n definition).run.run src with
  | error => rfl
  | ok ss =>
    simp only [okBind,runMap]
    congr 1
    funext s
    simp only [evalBind,fieldRun,bytes]
    cases f.read (Fit.projected src ws ⟨0,src.size⟩ s.2.1 4) 0 4 <;> rfl
end VersionOptic
