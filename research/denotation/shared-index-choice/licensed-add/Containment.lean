import Historic
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace StoredIndexComparison
theorem choose_eq : FrozenElection.choose sites text site goals = PathIndex.choose sites text site goals := by
  simp [FrozenElection.choose,PathIndex.choose]
theorem prep_eq : FrozenElection.prepare sites text allowed goals rs = PathIndex.prepare sites text allowed goals rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [FrozenElection.prepare,PathIndex.prepare,PathIndex.prepareWith,← choose_eq]
    rw [ih]
    cases FrozenElection.choose sites text r goals <;> rfl
theorem plan_eq : FrozenElection.planPathIndices f src text sites allowed fixed frame goals =
    planPathIndices f src text sites allowed fixed frame goals := by
  simp only [FrozenElection.planPathIndices,planPathIndices,prep_eq,PathIndex.prepare]
  cases PathIndex.prepareWith sites text allowed goals (fun _ _ => true) sites.toList with
  | error => rfl
  | ok v => cases v <;> rfl
theorem assign_eq : FrozenElection.assignPathIndices f src text sites linked initial allowed fixed frame goals =
    assignPathIndices f src text sites linked initial allowed fixed frame goals := by
  simp only [FrozenElection.assignPathIndices,assignPathIndices,plan_eq]
  cases planPathIndices f src text sites allowed fixed frame goals with
  | error => rfl
  | ok v => cases v <;> rfl
theorem stored_eq : FrozenElection.storedFromPlan src text p goals = storedFromPlan src text p goals := by
  simp only [FrozenElection.storedFromPlan,storedFromPlan,assign_eq]
  cases h : p.sites[0]? with
  | none => rfl
  | some q => cases assignPathIndices p.format src text p.sites q.field q.old (fun _ => true) p.fixed p.reads goals with
    | error => rfl
    | ok v => cases v <;> rfl
end StoredIndexComparison
namespace StoredIndexComparison
private def Extends (a b : Except String ByteArray) := ∀ v, a = .ok v → b = .ok v
private theorem bind_ext {a : Except String α} {f g : α → Except String ByteArray}
    (step : ∀ x, Extends (f x) (g x)) : Extends (a >>= f) (a >>= g) := by
  cases a with
  | error e => intro v h; contradiction
  | ok x => exact step x

private theorem keepFirst {x : Except String ByteArray} (fallback : String → Except String ByteArray)
    (h : x = .ok out) : (match x with | .ok ready => Except.ok ready | .error why => fallback why) = .ok out := by
  rw [h]

private theorem bindCongr {x : Except ε α} {f g : α → Except ε β} (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) := by
  cases x with | error => rfl | ok a => exact h a

theorem incumbent (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile)
    (s : PathNameSource) (arg named : ByteArray) :
    ∀ out, FrozenElection.storedRoleAppend a opts src e s arg named = .ok out →
      storedRoleAppend a opts src e s arg named = .ok out := by
  change Extends _ _
  unfold FrozenElection.storedRoleAppend storedRoleAppend
  simp only [stored_eq]
  apply bind_ext; intro
  apply bind_ext; intro
  apply bind_ext; intro
  cases namedAppendIndex? e s.view.format with
  | none => intro y h; contradiction
  | some site =>
    apply bind_ext; intro
    apply bind_ext; intro
    intro y h
    apply keepFirst
    refine Eq.trans ?_ h
    repeat' first | rfl | apply bindCongr; intro
end StoredIndexComparison
#print axioms StoredIndexComparison.incumbent
