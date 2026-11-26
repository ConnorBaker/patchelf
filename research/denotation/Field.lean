import ScalarDescription
import Init.Data.ByteArray.Lemmas
import Init.Data.Array.OfFn

/- Authoritative bytes with bounded local views. A span proves bounds, not
   ownership or alias freedom. Numeric writing is the SAME equivalence's inverse. -/
namespace ElfDenotation

abbrev Bytes (n : Nat) := Fin n → UInt8

structure Field (n width : Nat) where
  offset : Nat
  fits : offset + width ≤ n

def mkField? (n offset width : Nat) : Option (Field n width) :=
  if h : offset + width ≤ n then some ⟨offset, h⟩ else none

namespace Field
variable {n width other : Nat}

def index (f : Field n width) (i : Fin width) : Fin n :=
  ⟨f.offset + i.val, by have := i.isLt; have := f.fits; omega⟩

def getBytes (f : Field n width) (bytes : Bytes n) : Fin width → UInt8 :=
  fun i => bytes (f.index i)

def putBytes (f : Field n width) (bytes : Bytes n) (value : Fin width → UInt8) : Bytes n :=
  fun i => if h : f.offset ≤ i.val ∧ i.val < f.offset + width then
    value ⟨i.val - f.offset, by omega⟩ else bytes i

def read (f : Field n width) {α : Type} (meaning : (Fin width → UInt8) ≃ α)
    (bytes : Bytes n) : α := meaning (f.getBytes bytes)

def write (f : Field n width) {α : Type} (meaning : (Fin width → UInt8) ≃ α)
    (bytes : Bytes n) (value : α) : Bytes n := f.putBytes bytes (meaning.symm value)

def Disjoint (f : Field n width) (g : Field n other) : Prop :=
  f.offset + width ≤ g.offset ∨ g.offset + other ≤ f.offset

theorem disjoint_symm (f : Field n width) (g : Field n other) :
    f.Disjoint g ↔ g.Disjoint f := Or.comm

theorem getBytes_putBytes (f : Field n width) (bytes : Bytes n) (value : Fin width → UInt8) :
    f.getBytes (f.putBytes bytes value) = value := by
  funext i
  have h : f.offset ≤ f.offset + i.val ∧ f.offset + i.val < f.offset + width := by
    have := i.isLt
    omega
  simp [getBytes, putBytes, index, h]

theorem putBytes_getBytes (f : Field n width) (bytes : Bytes n) :
    f.putBytes bytes (f.getBytes bytes) = bytes := by
  funext i
  unfold putBytes
  split
  next inside =>
    apply congrArg bytes
    apply Fin.ext
    dsimp [getBytes, index]
    omega
  next outside => rfl

theorem read_write (f : Field n width) {α : Type} (meaning : (Fin width → UInt8) ≃ α)
    (bytes : Bytes n) (value : α) : f.read meaning (f.write meaning bytes value) = value := by
  simp [read, write, getBytes_putBytes]

theorem write_read (f : Field n width) {α : Type} (meaning : (Fin width → UInt8) ≃ α)
    (bytes : Bytes n) : f.write meaning bytes (f.read meaning bytes) = bytes := by
  simpa [read, write] using f.putBytes_getBytes bytes

theorem putBytes_frame (f : Field n width) (bytes : Bytes n) (value : Fin width → UInt8)
    (i : Fin n) (outside : i.val < f.offset ∨ f.offset + width ≤ i.val) :
    f.putBytes bytes value i = bytes i := by
  have h : ¬ (f.offset ≤ i.val ∧ i.val < f.offset + width) := by omega
  simp [putBytes, h]

theorem write_frame (f : Field n width) {α : Type} (meaning : (Fin width → UInt8) ≃ α)
    (bytes : Bytes n) (value : α) (i : Fin n)
    (outside : i.val < f.offset ∨ f.offset + width ≤ i.val) :
    f.write meaning bytes value i = bytes i := f.putBytes_frame bytes _ i outside

theorem getBytes_write_disjoint (f : Field n width) (g : Field n other)
    {α : Type} (meaning : (Fin width → UInt8) ≃ α) (bytes : Bytes n) (value : α)
    (separate : f.Disjoint g) : g.getBytes (f.write meaning bytes value) = g.getBytes bytes := by
  funext i
  apply f.write_frame meaning bytes value (g.index i)
  have := i.isLt
  dsimp [Disjoint] at separate
  dsimp [index]
  omega

theorem read_write_disjoint (f : Field n width) (g : Field n other)
    {α β : Type} (meaning : (Fin width → UInt8) ≃ α)
    (otherMeaning : (Fin other → UInt8) ≃ β) (bytes : Bytes n) (value : α)
    (separate : f.Disjoint g) :
    g.read otherMeaning (f.write meaning bytes value) = g.read otherMeaning bytes :=
  congrArg otherMeaning (f.getBytes_write_disjoint g meaning bytes value separate)

-- Any bounded observation of the preserved bytes is preserved, including a
-- separately defined string observation. No string semantics are assumed here.
theorem observe_write_disjoint (f : Field n width) (g : Field n other)
    {α β : Type} (meaning : (Fin width → UInt8) ≃ α)
    (observe : (Fin other → UInt8) → β) (bytes : Bytes n) (value : α)
    (separate : f.Disjoint g) :
    observe (g.getBytes (f.write meaning bytes value)) = observe (g.getBytes bytes) :=
  congrArg observe (f.getBytes_write_disjoint g meaning bytes value separate)
end Field

open ScalarDescriptionProbe
abbrev scalar16 := uint16
abbrev scalar64 := uint64

def uint32Fin : UInt32 ≃ Fin (2^32) where
  toFun := UInt32.toFin
  invFun := UInt32.ofFin
  left_inv := UInt32.ofFin_toFin
  right_inv := UInt32.toFin_ofFin

def scalar32 (order : ByteOrder) : (Fin 4 → UInt8) ≃ UInt32 :=
  (scalar order 4).trans ((finCongr (by decide)).trans uint32Fin.symm)

-- These are generic storage adapters, with no ELF interpretation.
def fromByteArray (bytes : ByteArray) : Bytes bytes.size := fun i => bytes[i.val]
def toByteArray {n : Nat} (bytes : Bytes n) : ByteArray := ⟨Array.ofFn bytes⟩

theorem toByteArray_size {n : Nat} (bytes : Bytes n) : (toByteArray bytes).size = n := by
  change (Array.ofFn bytes).size = n
  simp

theorem toByteArray_get {n : Nat} (bytes : Bytes n) (i : Fin n) :
    (toByteArray bytes)[i.val]'(by rw [toByteArray_size]; exact i.isLt) = bytes i := by
  show ByteArray.get (toByteArray bytes) i.val _ = bytes i
  unfold toByteArray ByteArray.get
  simp

theorem byteArray_roundtrip (bytes : ByteArray) :
    toByteArray (fromByteArray bytes) = bytes := by
  apply ByteArray.ext
  change Array.ofFn (fun i : Fin bytes.data.size => bytes.data[i.val]) = bytes.data
  exact Array.ofFn_getElem

theorem toByteArray_write_frame {n width : Nat} (f : Field n width) {α : Type}
    (meaning : (Fin width → UInt8) ≃ α) (bytes : Bytes n) (value : α) (i : Fin n)
    (outside : i.val < f.offset ∨ f.offset + width ≤ i.val) :
    (toByteArray (f.write meaning bytes value))[i.val]'(by rw [toByteArray_size]; exact i.isLt) =
      bytes i := by
  rw [toByteArray_get]
  exact f.write_frame meaning bytes value i outside

#guard (scalar32 .big (fun i => match i.val with
  | 0 => 0x12 | 1 => 0x34 | 2 => 0x56 | _ => 0x78)).toNat = 305419896

#print axioms Field.read_write
#print axioms Field.write_read
#print axioms Field.write_frame
#print axioms Field.read_write_disjoint
#print axioms Field.observe_write_disjoint
#print axioms scalar32
#print axioms byteArray_roundtrip
#print axioms toByteArray_write_frame
end ElfDenotation
