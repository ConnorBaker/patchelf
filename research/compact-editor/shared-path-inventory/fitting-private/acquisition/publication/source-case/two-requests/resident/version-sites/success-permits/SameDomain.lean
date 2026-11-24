import Admission
import ProjectedSites
open Editor Header Versions VersionOptic
open private grows from Frame
namespace VersionPermission

private theorem projection (src : ByteArray) (ws : Writes) (off : Nat) (fits : off+4 ≤ src.size) :
    (Fit.projected src ws ⟨off,4⟩ 0 4).size = 4 := by
  have growsAll (b : ByteArray) (ls : Writes) : b.size ≤ (emit b ls).size := by
    induction ls generalizing b with
    | nil => exact Nat.le_refl _
    | cons w tail ih => obtain ⟨p,r⟩ := w; exact Nat.le_trans (grows b r p) (ih _)
  have win := Fit.window src ws (⟨off,4⟩ : Area) 0 4 fits
  simp only [Nat.zero_add,Area.bytes,Area.stop,ByteArray.extract_extract,Nat.add_zero,Nat.min_self] at win
  rw [←win]
  simp only [ByteArray.size_extract,Nat.min_eq_left (Nat.le_trans fits (growsAll _ _))]
  omega

private theorem decode (f : Format) (bytes : ByteArray) (sz : bytes.size = 4) :
    f.read bytes 0 4 = .ok (numeric f bytes) := by
  have valid : ∃ n, f.read bytes 0 4 = .ok n := by
    simp only [Format.read,word,Nat.zero_add,sz,Nat.lt_irrefl,ite_false,Std.Legacy.Range.forIn_eq_forIn_range']
    exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := valid
  simp [hi,numeric,Except.toOption]

private theorem valuations (src : ByteArray) (ws : Writes) (f : Format) (ss : List (Named Unit))
    (fits : ∀ s ∈ ss, s.2.1+4 ≤ src.size) :
    filled src ws f ss = .ok (ss.map (valueAt (fun off => numeric f (Fit.projected src ws ⟨off,4⟩ 0 4)))) := by
  unfold filled
  induction ss with
  | nil => rfl
  | cons s tail ih =>
    rw [List.mapM_cons,decode _ _ (projection _ _ _ (fits _ List.mem_cons_self))]
    rw [ih (fun x hx => fits _ (List.mem_cons_of_mem _ hx))]
    rfl

/-- Every previously accepted assignment passes the staged checks, and conversely,
    including arbitrary extending writes. Bounds follow from original site election. -/
theorem sameDomain (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (d : Bool) (ss : List (Named Unit))
    (old : (sites f src.size p size n d).run.run src = .ok ss) (room : p + size ≤ src.size) (target : Named Unit → Nat) :
    ((∀ s ∈ ss, s.2.1+4 ≤ src.size) ∧
      (filled src ws f ss).toOption = some (ss.map fun s => (s.1,s.2.1,target s))) ↔
    ∀ s ∈ ss, numeric f (Fit.projected src ws ⟨s.2.1,4⟩ 0 4) = target s := by
  have fits (s) (h : s ∈ ss) := Nat.le_trans (bounded old s h) room
  rw [valuations _ _ _ _ fits]
  simp only [Except.toOption,Option.some.injEq,List.map_inj_left,valueAt,Prod.mk.injEq,true_and]
  exact ⟨And.right,fun h => ⟨fits,h⟩⟩
end VersionPermission
#print axioms VersionPermission.sameDomain
