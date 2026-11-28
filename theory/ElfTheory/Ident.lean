import ElfTheory.Coordinates
import ElfTheory.Meaning

namespace ElfTheory.Ident
open Coordinates

/-- The generic ABI places EI_OSABI and EI_ABIVERSION at offsets 7 and 8. -/
inductive Field | osAbi | abiVersion deriving DecidableEq

abbrev Requests := Request Field UInt8

private def offset : Field → Nat | .osAbi => 7 | .abiVersion => 8

def fields (b : ByteArray) (f : Field) : UInt8 := b[offset f]!

def setOsAbi (v : UInt8) : Requests := [(.inl .osAbi, v)]
def setAbiVersion (v : UInt8) : Requests := [(.inl .abiVersion, v)]
/-- A subscriber reads byte 7 at its original address. -/
def retainOsAbi (b : ByteArray) : Requests := [(.inl .osAbi, b[7]!)]

/-- The identification occupies 16 bytes and begins with ELFMAG. The rest of the file is opaque. -/
abbrev HasIdent (b : ByteArray) :=
  16 ≤ b.size ∧ b[0]! = 0x7f ∧ b[1]! = 0x45 ∧ b[2]! = 0x4c ∧ b[3]! = 0x46

private def store (b : ByteArray) (v : Field → UInt8) :=
  let put (src : ByteArray) (f : Field) := src.set! (offset f) (v f)
  put (put b .osAbi) .abiVersion

private theorem fields_store (b : ByteArray) (h : 16 ≤ b.size) (v : Field → UInt8) :
    fields (store b v) = v := by
  funext f
  cases f <;> simp [fields, store, offset, show 7 < b.size by omega, show 8 < b.size by omega]

private def representative : Meaning.Representatives fields (fun b _ => HasIdent b) :=
  fun b v h => ⟨store b v, fields_store b h.1 v⟩

/-- Derive the file operation from the semantic update and the two-cell representation. -/
def edit? (b : ByteArray) (q : Requests) : Option ByteArray :=
  if h : HasIdent b ∧ Consistent q then some (Meaning.derive representative (update q) b h.1).val
  else none

theorem succeeds_iff (b : ByteArray) (q : Requests) :
    (edit? b q).isSome ↔ HasIdent b ∧ Consistent q := by
  by_cases h : HasIdent b <;> by_cases c : Consistent q <;> simp [edit?, h, c]

theorem realizes (b : ByteArray) (q : Requests) (h : HasIdent b) (c : Consistent q) :
    ∃ out, edit? b q = some out ∧ HasIdent out ∧ out.size = b.size ∧ Satisfies q (fields out) ∧
      (∀ f, (∀ v, (.inl f, v) ∉ q) → fields out f = fields b f) ∧
      (∀ i, 7 ≠ i → 8 ≠ i → out[i]? = b[i]?) := by
  let made := Meaning.derive representative (update q) b h
  refine ⟨made.val, by rw [edit?, dite_eq_left ⟨h, c⟩], ?_, by simp [made, Meaning.derive, representative, store], ?_, ?_, ?_⟩
  · simpa [made, Meaning.derive, representative, HasIdent, store, offset] using h
  · rw [made.property]; exact (satisfies_update_iff ..).2 c
  · rw [made.property]; exact unchanged q (fields b)
  · intro i h7 h8
    by_cases hi : i < b.size <;> simp [made, Meaning.derive, representative, store, offset, hi, h7, h8]

/-- Independence of raw field values. Their target ABI interpretation can depend on the pair. -/
theorem independent (abi version : UInt8) : Consistent (setOsAbi abi ++ setAbiVersion version) := by
  simp [Consistent, setOsAbi, setAbiVersion, Sum.isLeft]

theorem retained_alias (b : ByteArray) (abi version : UInt8) :
    Consistent (setOsAbi abi ++ setAbiVersion version ++ retainOsAbi b) ↔ abi = b[7]! := by
  simp [Consistent, setOsAbi, setAbiVersion, retainOsAbi, Sum.isLeft]
  exact Eq.symm

end ElfTheory.Ident
