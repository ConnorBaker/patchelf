import VersionMeaningReplay
import SymbolDataFrame
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat

/-- Replay only the entries actually returned by a successful chain. -/
theorem walk_frame {α : Type} (step next : Nat → Nat → Except String (α × Nat))
    {minimum offset room : Nat} {rows : List α} (hit : SharedRelativeChain.walk minimum step offset room = .ok rows)
    (keep : ∀ p r item n, item ∈ rows → step p r = .ok (item,n) → next p r = .ok (item,n)) :
    SharedRelativeChain.walk minimum next offset room = .ok rows := by
  induction room using Nat.strong_induction_on generalizing offset rows with
  | ind room ih =>
    rw [SharedRelativeChain.walk] at hit ⊢
    split at hit
    · next enough =>
      rw [dite_eq_left enough]
      cases h : step offset room with
      | error e => simp [h,Bind.bind,Except.bind] at hit
      | ok x =>
        obtain ⟨item,n⟩ := x
        simp only [h,Bind.bind,Except.bind] at hit
        by_cases zero : n = 0
        · simp [zero,Pure.pure,Except.pure] at hit
          subst rows
          rw [keep offset room item n (by simp) h]
          simp [zero,Bind.bind,Except.bind,Pure.pure,Except.pure]
        · simp only [dite_eq_right zero] at hit
          split at hit
          · next forwards =>
            cases tail : SharedRelativeChain.walk minimum step (offset+n) (room-n) with
            | error e => simp [tail] at hit
            | ok xs =>
              simp [tail,Pure.pure,Except.pure] at hit
              subst rows
              rw [keep offset room item n (by simp) h]
              simp only [Bind.bind,Except.bind,dite_eq_right zero,dite_eq_left forwards]
              rw [ih (room-n) (by omega) tail (fun p r a k m => keep p r a k (List.mem_cons_of_mem _ m))]
              rfl
          · cases hit
    · cases hit

abbrev Range := Nat × Nat
def clear (supports writes : List Range) : Bool :=
  supports.all fun span => writes.all fun w =>
    decide (RuntimeTrailingRemoval.Apart span.1 span.2 w.1 w.2)

theorem cleared {source target : Buffer} {supports writes : List Range}
    (safe : clear supports writes = true) (member : (base,size) ∈ supports)
    (frame : ∀ i, (∀ w ∈ writes, i < w.1 ∨ w.1+w.2 ≤ i) → target.byte i = source.byte i) :
    VersionWindowReplay.BytesAgree source target base size := by
  intro i lo hi
  apply frame
  intro w hw
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp safe _ member) w hw)
  change base+size ≤ w.1 ∨ w.1+w.2 ≤ base at h
  omega

theorem text_frame {s t : Buffer} {pool : Versions.Window}
    (hit : RoleCore.readText s pool.offset pool.size idx = .ok name)
    (grows : s.size ≤ t.size)
    (bytes : VersionWindowReplay.BytesAgree s t (pool.offset+idx) (name.val.length+1)) :
    RoleCore.readText t pool.offset pool.size idx = .ok name := by
  have h := RoleCore.readText_observed hit
  obtain ⟨field,fits,inside,_,room⟩ :=
    cstringAt_success s pool.offset pool.size idx name.val h
  apply RuntimePoolText.text_complete
  apply CStringLocalFrame.cstringAt_prefix_transport s t pool.offset pool.size idx
    pool.offset pool.size idx name.val h inside room (by have := field.fits; omega)
  intro i
  exact bytes _ (by omega) (by have := i.isLt; omega)
end ElfDenotation.PackageVersions
