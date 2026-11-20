import VersionPairs
open Patchelf.Elf ClassView PathVersionNeeds
namespace CacheVersions.Readings

/-- Clients requesting the value can obtain it by executing its proved-successful source read. -/
def imports (r : Readings src out s t) : List (Nat × List Imports) :=
  match h : importsAt src s r.demand with
  | .ok b => b
  | .error _ => False.elim (by obtain ⟨_,ok,_⟩ := r.agreed; simp [h] at ok)

theorem beforeImports (r : Readings src out s t) : importsAt src s r.demand = .ok r.imports := by
  obtain ⟨b,h,_⟩ := r.agreed
  unfold imports
  split <;> simp_all

theorem afterImports (r : Readings src out s t) : importsAt out t r.demand = .ok r.imports := by
  obtain ⟨b,h,k⟩ := r.agreed
  rw [k,← h,r.beforeImports]

end CacheVersions.Readings
