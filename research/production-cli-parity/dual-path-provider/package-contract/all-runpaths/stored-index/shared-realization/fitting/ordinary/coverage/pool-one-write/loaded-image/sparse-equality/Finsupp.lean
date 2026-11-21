import Canonical
import Mathlib.Data.Finsupp.Defs
namespace ObjectSparse

noncomputable def asFinsupp (n : Nat) (m : Std.ExtHashMap Nat UInt8) : Fin n →₀ UInt8 :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => value (n,m) i.val)

theorem beq_finsupp (n : Nat) (a b : Std.ExtHashMap Nat UInt8)
    (ha : Normal (n,a)) (hb : Normal (n,b)) :
    (a == b) = true ↔ asFinsupp n a = asFinsupp n b := by
  have eq := eq_iff (n,a) (n,b) ha hb
  simp only [beq_iff_eq,Prod.mk.injEq,true_and] at eq ⊢
  rw [eq, Finsupp.ext_iff]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩
end ObjectSparse
