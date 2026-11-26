import Field

/-! One read-effect computation, with a support/frame proof derived by its
constructors. The support is currently ordinary data; erasure is not claimed. -/
namespace ElfDenotation

structure ReadOutcome (n : Nat) (α : Type) where
  value : Except String α
  support : List (Fin n)

structure Read (n : Nat) (α : Type) where
  run : Bytes n → ReadOutcome n α
  frame : ∀ source target, (∀ i ∈ (run source).support, source i = target i) →
    run target = run source

namespace Read
variable {n : Nat} {α β γ : Type}

@[ext] theorem ext (left right : Read n α) (same : left.run = right.run) : left = right := by
  cases left
  cases right
  cases same
  rfl

def pure (value : α) : Read n α where
  run _ := ⟨.ok value, []⟩
  frame _ _ _ := rfl

def fail (message : String) : Read n α where
  run _ := ⟨.error message, []⟩
  frame _ _ _ := rfl

def readField (field : Field n width) : Read n (Fin width → UInt8) where
  run source := ⟨.ok (field.getBytes source), (List.finRange width).map field.index⟩
  frame source target agrees := by
    have values : field.getBytes target = field.getBytes source := by
      funext i
      exact (agrees (field.index i) (by simp)).symm
    simp only [values]

def bindRun (first : Read n α) (next : α → Read n β) (source : Bytes n) : ReadOutcome n β :=
  let one := first.run source
  match one.value with
  | .error message => ⟨.error message, one.support⟩
  | .ok value =>
    let two := (next value).run source
    ⟨two.value, one.support ++ two.support⟩

def bind (first : Read n α) (next : α → Read n β) : Read n β where
  run := bindRun first next
  frame source target agrees := by
    cases valueEq : (first.run source).value with
    | error message =>
      have firstAgrees : ∀ i ∈ (first.run source).support, source i = target i := by
        simpa [bindRun, valueEq] using agrees
      have firstSame := first.frame source target firstAgrees
      simp [bindRun, firstSame, valueEq]
    | ok value =>
      have firstAgrees : ∀ i ∈ (first.run source).support, source i = target i := by
        intro i member
        exact agrees i (by simp [bindRun, valueEq, member])
      have secondAgrees : ∀ i ∈ ((next value).run source).support, source i = target i := by
        intro i member
        exact agrees i (by simp [bindRun, valueEq, member])
      have firstSame := first.frame source target firstAgrees
      have secondSame := (next value).frame source target secondAgrees
      simp [bindRun, firstSame, valueEq, secondSame]

instance : Monad (Read n) where
  pure := pure
  bind := bind

instance : MonadExceptOf String (Read n) where
  throw := fail
  tryCatch first handler :=
    { run := fun source =>
        let one := first.run source
        match one.value with
        | .ok value => ⟨.ok value, one.support⟩
        | .error message =>
          let two := (handler message).run source
          ⟨two.value, one.support ++ two.support⟩
      frame := by
        intro source target agrees
        cases valueEq : (first.run source).value with
        | ok value =>
          have firstAgrees : ∀ i ∈ (first.run source).support, source i = target i := by
            simpa [valueEq] using agrees
          have firstSame := first.frame source target firstAgrees
          simp [firstSame, valueEq]
        | error message =>
          have firstAgrees : ∀ i ∈ (first.run source).support, source i = target i := by
            intro i member
            exact agrees i (by simp [valueEq, member])
          have secondAgrees : ∀ i ∈ ((handler message).run source).support, source i = target i := by
            intro i member
            exact agrees i (by simp [valueEq, member])
          have firstSame := first.frame source target firstAgrees
          have secondSame := (handler message).frame source target secondAgrees
          simp [firstSame, valueEq, secondSame] }

/-- Bounds checks and guards have no byte dependencies of their own. -/
def lift (value : Except String α) : Read n α :=
  match value with
  | .ok value => pure value
  | .error message => fail message

def require (condition : Bool) (message : String) : Read n Unit :=
  if condition then pure () else fail message

/-- A bounded update outside the source-computed support preserves discovery. -/
theorem frame_putBytes (reader : Read n α) (field : Field n width)
    (source : Bytes n) (value : Fin width → UInt8)
    (outside : ∀ i ∈ (reader.run source).support,
      i.val < field.offset ∨ field.offset + width ≤ i.val) :
    reader.run (field.putBytes source value) = reader.run source :=
  reader.frame source _ (fun i member => (field.putBytes_frame source value i (outside i member)).symm)

theorem frame_write (reader : Read n α) (field : Field n width)
    {β : Type} (meaning : (Fin width → UInt8) ≃ β)
    (source : Bytes n) (value : β)
    (outside : ∀ i ∈ (reader.run source).support,
      i.val < field.offset ∨ field.offset + width ≤ i.val) :
    reader.run (field.write meaning source value) = reader.run source :=
  reader.frame_putBytes field source _ outside

#print axioms readField
#print axioms bind
#print axioms frame_putBytes
#print axioms frame_write

end Read
end ElfDenotation
