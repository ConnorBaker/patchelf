import AcquirePlannedExact
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FixedOrigin.GrowingNames.SymbolTrace
private theorem eraseCast {a b : ByteArray} (same : a=b) (h : E (Acquisition a)=E (Acquisition b))
    (x : E (Acquisition a)) : Acquisition.value <$> h.mp x = Acquisition.value <$> x := by subst b; rfl

theorem exactEncoded (m : PlannedView t) :
    Acquisition.value <$> acquireEncoded m = Subtype.val <$> captureEncoded m := by
  unfold acquireEncoded captureEncoded
  rw [eraseCast (zeroFilled t),exactPlanned]
  dsimp (config := {zeta := true, iota := false, proj := false}) only
  generalize h : capture m ByteArray.empty ⟨0,0⟩ (Nat.le_refl _) (Nat.zero_le _) (zeroClear t) = x
  cases x <;> simp only [Bind.bind,Except.bind,Functor.map,Except.map,pure,Except.pure]
end FixedOrigin.GrowingNames.SymbolTrace
#print axioms FixedOrigin.GrowingNames.SymbolTrace.exactEncoded
