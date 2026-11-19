import PairedNeed
import Batteries.Data.List.Basic
namespace ElfDenotation.FiniteNeed.Paired
variable {Text : Type} [DecidableEq Text] {R : Text → Text → Prop} {ρ : Nat → Nat}

def Aliases (R : Text → Text → Prop) (a b : List Text) : Prop :=
  ∀ x y, R x y → (x ∈ a ↔ y ∈ b)
def Row (R : Text → Text → Prop) (ρ : Nat → Nat) (a b : Resident Text) : Prop :=
  b.id = ρ a.id ∧ Aliases R a.names b.names

theorem names_of_rows {ra rb : List (Resident Text)}
    (h : List.Forall₂ (Row R ρ) ra rb) : Names R ρ ra rb := by
  induction h with
  | nil => intro x y related; rfl
  | @cons a b ra rb head tail ih =>
    intro x y related
    have member := head.2 x y related
    simp only [resident]
    by_cases hit : x ∈ a.names
    · have hitB := member.mp hit
      simpa only [hit,hitB,↓reduceIte,Option.map_some] using congrArg some head.1
    · have hitB : y ∉ b.names := fun yes => hit (member.mpr yes)
      simpa only [hit,hitB,↓reduceIte] using ih x y related

omit [DecidableEq Text] in
/-- Ordered matching-ID tests and union membership, not injective name mapping. -/
theorem addAlias_rows {ra rb : List (Resident Text)} {objectA objectB : Nat} {x y : Text}
    {namesA namesB : Nat → List Text}
    (rows : List.Forall₂ (Row R ρ) ra rb) (ids : objectB = ρ objectA)
    (newAliases : Aliases R (x :: namesA objectA) (y :: namesB objectB))
    (aligned : ∀ a ∈ ra, ∀ b ∈ rb, Row R ρ a b →
      (b.id = objectB ↔ a.id = objectA))
    (updated : ∀ a ∈ ra, ∀ b ∈ rb, Row R ρ a b → a.id = objectA →
      Aliases R (x :: a.names) (y :: b.names)) :
    List.Forall₂ (Row R ρ) (addAlias namesA x objectA ra) (addAlias namesB y objectB rb) := by
  revert aligned updated
  induction rows with
  | nil =>
    intro _ _
    exact .cons ⟨ids,newAliases⟩ .nil
  | @cons a b ra rb head tail ih =>
    intro aligned updated
    have same := aligned a (by simp) b (by simp) head
    by_cases found : a.id = objectA
    · have foundB : b.id = objectB := same.mpr found
      simp only [addAlias,found,foundB,↓reduceIte]
      exact .cons ⟨ids,updated a (by simp) b (by simp) head found⟩ tail
    · have foundB : b.id ≠ objectB := fun eq => found (same.mp eq)
      simp only [addAlias,found,foundB,↓reduceIte]
      apply List.Forall₂.cons head
      exact ih
        (fun aa ha bb hb row => aligned aa (by simp [ha]) bb (by simp [hb]) row)
        (fun aa ha bb hb row eq => updated aa (by simp [ha]) bb (by simp [hb]) row eq)

theorem registration_names {Text C D Fault : Type} [DecidableEq Text]
    {R : Text → Text → Prop} {ρ : Nat → Nat} {a : Env Text C Fault} {b : Env Text D Fault}
    {x y : Text} {object : Nat} {ra rb : List (Resident Text)}
    (rows : List.Forall₂ (Row R ρ) ra rb)
    (canonical : b.canonical (ρ object) = ρ (a.canonical object))
    (newAliases : Aliases R (x :: a.sonames (a.canonical object))
      (y :: b.sonames (b.canonical (ρ object))))
    (aligned : ∀ aa ∈ ra, ∀ bb ∈ rb, Row R ρ aa bb →
      (bb.id = b.canonical (ρ object) ↔ aa.id = a.canonical object))
    (updated : ∀ aa ∈ ra, ∀ bb ∈ rb, Row R ρ aa bb → aa.id = a.canonical object →
      Aliases R (x :: aa.names) (y :: bb.names)) :
    Names R ρ (register a x object ra).2 (register b y (ρ object) rb).2 :=
  names_of_rows (addAlias_rows rows canonical newAliases aligned updated)

#print axioms names_of_rows
#print axioms addAlias_rows
#print axioms registration_names
end ElfDenotation.FiniteNeed.Paired
