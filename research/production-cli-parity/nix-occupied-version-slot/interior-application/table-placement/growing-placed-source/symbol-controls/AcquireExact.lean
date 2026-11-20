import TraceAcquire
import TraceExact
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FixedOrigin.GrowingNames.SymbolTrace
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] core trace pathNameSource
private theorem markedOk (a : E α) (h : a=.ok x) : StoredNeeded.marked a = .ok ⟨x,h⟩ := by subst a; rfl
private theorem markedErr (a : E α) (h : a=.error e) : StoredNeeded.marked a = .error e := by subst a; rfl

theorem exactReads (b : ByteArray) (m : PlannedView t) (head : Active b m) (vh : view b = .ok m.v)
    (size : b.size = n) (reads : PlannedReads m.v m.v.format b) :
    Acquisition.value <$> acquireReads b m.v m.v.format n reads.toReads
      (actual_core head.format head.supported vh) size reads.supports =
    Subtype.val <$> captureWith m head vh size reads := by
  have eq := Exact.projected m.v m.v.format n reads.toReads
  change (Option.map (Source.value m.v) <$> trace m.v m.v.format n reads.toReads) = _ at eq
  unfold acquireReads captureWith
  obtain ⟨x,h⟩ : ∃ x, trace m.v m.v.format n reads.toReads = x := ⟨_,rfl⟩
  rw [h] at eq
  cases x with
  | error e =>
    have hc : core m.v m.v.format n reads.toReads = .error e := eq.symm
    simp only [markedErr _ h,markedErr _ hc,Bind.bind,Except.bind,Functor.map,Except.map]
  | ok o =>
    cases o with
    | none =>
      have hc : core m.v m.v.format n reads.toReads = .ok none := eq.symm
      simp only [markedOk _ h,markedOk _ hc,Bind.bind,Except.bind,Functor.map,Except.map]
      rfl
    | some data =>
      have hc : core m.v m.v.format n reads.toReads = .ok (some (data.value m.v)) := eq.symm
      simp only [markedOk _ h,markedOk _ hc,Bind.bind,Except.bind,Functor.map,Except.map]
      rfl

private theorem mapB (a : E α) (f : β → γ) (g : δ → γ) (k : α → E β) (l : α → E δ)
    (same : ∀ x, f <$> k x = g <$> l x) : f <$> (a >>= k) = g <$> (a >>= l) := by
  cases a with
  | error => rfl
  | ok x => exact same x

theorem exactPlanned (m : PlannedView t) (src : ByteArray) (r : FileTrailer.Interval)
    (ord : r.start ≤ r.stop) (old : r.stop ≤ src.size) (cl : Clear t r) :
    Acquisition.value <$> acquirePlanned m src r ord old cl =
      Subtype.val <$> capture m src r ord old cl := by
  unfold acquirePlanned capture captureCounts
  apply mapB; rintro ⟨facts⟩
  apply mapB; intro cs
  simp only [bind_pure]
  exact exactReads _ m facts.active facts.viewOk facts.size _

private theorem eraseCast {a b : ByteArray} (same : a=b) (h : E (Acquisition a)=E (Acquisition b))
    (x : E (Acquisition a)) : Acquisition.value <$> h.mp x = Acquisition.value <$> x := by subst b; rfl

theorem exactEncoded (m : PlannedView t) :
    Acquisition.value <$> acquireEncoded m = Subtype.val <$> captureEncoded m := by
  unfold acquireEncoded captureEncoded
  rw [eraseCast (zeroFilled t),exactPlanned]
  dsimp only
  generalize h : capture m ByteArray.empty ⟨0,0⟩ (Nat.le_refl _) (Nat.zero_le _) (zeroClear t) = x
  cases x <;> rfl
end FixedOrigin.GrowingNames.SymbolTrace
#print axioms FixedOrigin.GrowingNames.SymbolTrace.exactPlanned
