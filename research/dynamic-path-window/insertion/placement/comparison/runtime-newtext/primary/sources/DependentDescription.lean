import SharedDefinitionEquiv
import Mathlib.Logic.Equiv.Basic

/- Dependent class-selected ELF header boundary, not a complete ELF header parser.
   Reuses the SAME Description.interpret from SharedDefinitionEquiv.lean.
   Byte order is validated/retained; scalar endian interpretation is not claimed. -/
namespace DependentDescriptionProbe
open SharedDefinitionProbe

abbrev Ident := Fin 16 → UInt8
abbrev Wire (tail : Nat) := Fin (16 + tail) → UInt8

def classBodyWidth (ident : Ident) : Nat := if ident 4 = 1 then 36 else 48

def bodyWidth (tail : Nat) (ident : Ident) := min tail (classBodyWidth ident)

abbrev Viewed (tail : Nat) :=
  Σ ident : Ident, (Fin (bodyWidth tail ident) → UInt8) ×
    (Fin (tail - bodyWidth tail ident) → UInt8)

-- The primitive byte split is the original shared constructor, not a new codec.
def bodyInterpret (tail : Nat) (ident : Ident) :
    (Fin tail → UInt8) ≃
      ((Fin (bodyWidth tail ident) → UInt8) ×
       (Fin (tail - bodyWidth tail ident) → UInt8)) :=
  (Equiv.arrowCongr (finCongr (by
    simp only [Description.width]
    unfold bodyWidth
    have := Nat.min_le_left tail (classBodyWidth ident)
    omega)) (Equiv.refl UInt8)).trans <|
    (Description.pair (.opaque (bodyWidth tail ident))
      (.opaque (tail - bodyWidth tail ident))).interpret

-- One dependent reversible interpretation. The second layout depends on ident.
def interpret (tail : Nat) : Wire tail ≃ Viewed tail :=
  (Description.pair (.opaque 16) (.opaque tail)).interpret |>.trans <|
    (Equiv.sigmaEquivProd Ident (Fin tail → UInt8)).symm.trans <|
      Equiv.sigmaCongrRight (bodyInterpret tail)

def validIdent (ident : Ident) : Prop :=
  ident 0 = 0x7f ∧ ident 1 = 0x45 ∧ ident 2 = 0x4c ∧ ident 3 = 0x46 ∧
  (ident 4 = 1 ∨ ident 4 = 2) ∧ (ident 5 = 1 ∨ ident 5 = 2) ∧ ident 6 = 1

instance (ident : Ident) : Decidable (validIdent ident) := by
  unfold validIdent
  infer_instance

def Valid (tail : Nat) (view : Viewed tail) : Prop :=
  validIdent view.1 ∧ classBodyWidth view.1 ≤ tail

instance (tail : Nat) (view : Viewed tail) : Decidable (Valid tail view) := by
  unfold Valid
  infer_instance

-- Restriction is DERIVED from the same interpretation and a decidable predicate.
def accepted (tail : Nat) :
    {wire : Wire tail // Valid tail (interpret tail wire)} ≃
      {view : Viewed tail // Valid tail view} :=
  (interpret tail).subtypeEquivOfSubtype

def read? (tail : Nat) (wire : Wire tail) : Option {view : Viewed tail // Valid tail view} :=
  if h : Valid tail (interpret tail wire) then some (accepted tail ⟨wire, h⟩) else none

abbrev write (tail : Nat) := (accepted tail).symm

theorem roundtripWire (tail : Nat) (wire : {w : Wire tail // Valid tail (interpret tail w)}) :
    write tail (accepted tail wire) = wire := (accepted tail).symm_apply_apply wire

theorem roundtripView (tail : Nat) (view : {v : Viewed tail // Valid tail v}) :
    accepted tail (write tail view) = view := (accepted tail).apply_symm_apply view

theorem readWrite (tail : Nat) (view : {v : Viewed tail // Valid tail v}) :
    read? tail (write tail view).val = some view := by
  unfold read?
  rw [dite_eq_left (write tail view).property]
  exact congrArg some (roundtripView tail view)

theorem writeRead (tail : Nat) (wire : Wire tail)
    (view : {v : Viewed tail // Valid tail v}) (h : read? tail wire = some view) :
    (write tail view).val = wire := by
  unfold read? at h
  split at h
  next valid =>
    have heq := Option.some.inj h
    rw [← heq]
    exact congrArg Subtype.val (roundtripWire tail ⟨wire, valid⟩)
  next invalid => contradiction

-- In particular, the entire uninterpreted remainder survives reconstruction.
theorem preserveResidual (tail : Nat) (view : {v : Viewed tail // Valid tail v}) :
    (⟨tail - bodyWidth tail (interpret tail (write tail view).val).1,
      (interpret tail (write tail view).val).2.2⟩ : Σ n, Fin n → UInt8) =
    ⟨tail - bodyWidth tail view.val.1, view.val.2.2⟩ := by
  have h := congrArg Subtype.val (roundtripView tail view)
  exact congrArg (fun v : Viewed tail =>
    (⟨tail - bodyWidth tail v.1, v.2.2⟩ : Σ n, Fin n → UInt8)) h

theorem acceptedBodyWidth (tail : Nat) (view : {v : Viewed tail // Valid tail v}) :
    bodyWidth tail view.val.1 = classBodyWidth view.val.1 :=
  Nat.min_eq_right view.property.2

theorem class32Width (i : Ident) (h : i 4 = 1) : 16 + classBodyWidth i = 52 := by
  simp [classBodyWidth, h]

theorem class64Width (i : Ident) (h : i 4 = 2) : 16 + classBodyWidth i = 64 := by
  have hn : i 4 ≠ 1 := by rw [h]; decide
  simp [classBodyWidth, hn]

theorem acceptedHeaderWidth (tail : Nat) (view : {v : Viewed tail // Valid tail v}) :
    16 + bodyWidth tail view.val.1 = 52 ∨ 16 + bodyWidth tail view.val.1 = 64 := by
  rw [acceptedBodyWidth tail view]
  rcases view.property.1.2.2.2.2.1 with h | h
  · exact Or.inl (class32Width _ h)
  · exact Or.inr (class64Width _ h)

-- Literal ident captured from /bin/ls in this audit; validation is a kernel proof.
def capturedIdent : Ident := fun i =>
  if i.val = 0 then 0x7f else if i.val = 1 then 0x45 else
  if i.val = 2 then 0x4c else if i.val = 3 then 0x46 else
  if i.val = 4 then 2 else if i.val = 5 then 1 else
  if i.val = 6 then 1 else 0

theorem capturedIdentValid : validIdent capturedIdent := by decide

def capturedWire : Wire 48 := fun i =>
  if h : i.val < 16 then capturedIdent ⟨i.val, h⟩ else 0

theorem capturedAccepted : Valid 48 (interpret 48 capturedWire) := by decide

theorem acceptedNonempty : Nonempty {v : Viewed 48 // Valid 48 v} :=
  ⟨accepted 48 ⟨capturedWire, capturedAccepted⟩⟩

-- Synthetic bytes preserve unknown ident/payload/trailing bytes by identity.
def fixture (tail : Nat) (elfClass encoding : UInt8) : Wire tail := fun i =>
  if i.val = 0 then 0x7f else if i.val = 1 then 0x45 else
  if i.val = 2 then 0x4c else if i.val = 3 then 0x46 else
  if i.val = 4 then elfClass else if i.val = 5 then encoding else
  if i.val = 6 then 1 else UInt8.ofNat (i.val + 73)

def summary (tail : Nat) (wire : Wire tail) : Option (Nat × Nat × Nat × Bool) := do
  let v ← read? tail wire
  let rebuilt := (write tail v).val
  pure (v.val.1 4 |>.toNat, 16 + bodyWidth tail v.val.1,
    tail - bodyWidth tail v.val.1,
    (List.finRange (16 + tail)).all (fun i => rebuilt i == wire i))

#eval summary 36 (fixture 36 1 1)  -- ELF32 LE, exactly 52 bytes
#eval summary 36 (fixture 36 1 2)  -- ELF32 BE
#eval summary 48 (fixture 48 2 1)  -- ELF64 LE, exactly 64 bytes
#eval summary 48 (fixture 48 2 2)  -- ELF64 BE
#eval summary 55 (fixture 55 2 1)  -- ELF64 with 7 trailing unknown bytes
#eval summary 36 (fixture 36 2 1)  -- truncated ELF64 rejected
#eval summary 48 (fixture 48 0 1)  -- invalid class rejected
#eval summary 48 (fixture 48 2 3)  -- invalid encoding rejected
#eval summary 48 (fun i => if i.val = 0 then 0 else fixture 48 2 1 i) -- bad magic

#guard summary 36 (fixture 36 1 1) == some (1, 52, 0, true)
#guard summary 36 (fixture 36 1 2) == some (1, 52, 0, true)
#guard summary 48 (fixture 48 2 1) == some (2, 64, 0, true)
#guard summary 48 (fixture 48 2 2) == some (2, 64, 0, true)
#guard summary 55 (fixture 55 2 1) == some (2, 64, 7, true)
#guard (summary 36 (fixture 36 2 1)).isNone
#guard (summary 48 (fixture 48 0 1)).isNone
#guard (summary 48 (fixture 48 2 3)).isNone
#guard (summary 48 (fun i => if i.val = 0 then 0 else fixture 48 2 1 i)).isNone

-- Nonvacuity on a native ELF file; every byte participates in reconstruction.
def inspectNative (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  if h : 16 ≤ bytes.size then
    let tail := bytes.size - 16
    let wire : Wire tail := fun i => bytes[i.val]'(by
      have hi := i.isLt
      dsimp [tail] at hi
      omega)
    IO.println s!"native_ident={bytes.extract 0 16 |>.data.toList}"
    IO.println s!"native_summary={repr (summary tail wire)}"
  else
    IO.println "native input too short for ident"

#eval inspectNative "/bin/ls"

#print axioms interpret
#print axioms accepted
#print axioms roundtripWire
#print axioms roundtripView
#print axioms readWrite
#print axioms writeRead
#print axioms acceptedHeaderWidth
#print axioms preserveResidual
#print axioms acceptedBodyWidth
#print axioms capturedIdentValid
#print axioms capturedAccepted
#print axioms acceptedNonempty
end DependentDescriptionProbe
