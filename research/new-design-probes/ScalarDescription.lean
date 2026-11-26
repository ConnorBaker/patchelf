import DependentDescription
import Init.Data.UInt.Lemmas

/- One numeric byte interpretation. Writing is its generic inverse, never a
   separately authored shift/mask loop. No Fintype enumeration is used. -/
namespace ScalarDescriptionProbe
open SharedDefinitionProbe DependentDescriptionProbe

inductive ByteOrder where | little | big deriving Repr

-- Primitive structure-wrapper isomorphisms; both laws reduce to rfl.
def byteFin : UInt8 ≃ Fin 256 where
  toFun := UInt8.toFin
  invFun := UInt8.ofFin
  left_inv := UInt8.ofFin_toFin
  right_inv := UInt8.toFin_ofFin

def uint16Fin : UInt16 ≃ Fin 65536 where
  toFun := UInt16.toFin
  invFun := UInt16.ofFin
  left_inv := UInt16.ofFin_toFin
  right_inv := UInt16.toFin_ofFin

def uint64Fin : UInt64 ≃ Fin (2^64) where
  toFun := UInt64.toFin
  invFun := UInt64.ofFin
  left_inv := UInt64.ofFin_toFin
  right_inv := UInt64.toFin_ofFin

-- Recursive radix256 interpretation: first byte is most significant.
-- finProdFinEquiv already supplies the inverse div/mod and their proofs.
def bigEndian : (n : Nat) → (Fin n → UInt8) ≃ Fin (256^n)
  | 0 => (show (Fin 0 → UInt8) ≃ Fin 1 from Equiv.ofUnique _ _)
  | n+1 =>
    (Equiv.arrowCongr (finCongr (by simp only [Description.width]; omega)) (Equiv.refl UInt8)).trans <|
    (Description.pair (.opaque 1) (.opaque n)).interpret |>.trans <|
      (Equiv.prodCongr ((Equiv.funUnique (Fin 1) UInt8).trans byteFin)
        (bigEndian n)).trans <|
      finProdFinEquiv.trans (finCongr (by simp [Nat.pow_succ, Nat.mul_comm]))

-- Both byte orders are one constructor plus a position permutation.
def scalar (order : ByteOrder) (n : Nat) : (Fin n → UInt8) ≃ Fin (256^n) :=
  (Equiv.arrowCongr
    (match order with | .little => Fin.revPerm | .big => Equiv.refl _)
    (Equiv.refl UInt8)).trans (bigEndian n)

def uint16 (order : ByteOrder) : (Fin 2 → UInt8) ≃ UInt16 :=
  (scalar order 2).trans uint16Fin.symm

def uint64 (order : ByteOrder) : (Fin 8 → UInt8) ≃ UInt64 :=
  (scalar order 8).trans ((finCongr (by decide)).trans uint64Fin.symm)

theorem scalarBytesRoundtrip (order : ByteOrder) (n : Nat) (b : Fin n → UInt8) :
    (scalar order n).symm (scalar order n b) = b := (scalar order n).symm_apply_apply b

theorem scalarValueRoundtrip (order : ByteOrder) (n : Nat) (v : Fin (256^n)) :
    scalar order n ((scalar order n).symm v) = v := (scalar order n).apply_symm_apply v

-- Same description gives e_type, e_machine, and ALL remaining header bytes.
def fieldInterpret (order : ByteOrder) (rest : Nat) :
    (Fin (4+rest) → UInt8) ≃ UInt16 × UInt16 × (Fin rest → UInt8) :=
  (Equiv.arrowCongr (finCongr (by simp only [Description.width]; omega))
    (Equiv.refl UInt8)).trans <|
  ((Description.pair (.opaque 2) (.pair (.opaque 2) (.opaque rest))).interpret).trans <|
    Equiv.prodCongr (uint16 order) (Equiv.prodCongr (uint16 order) (Equiv.refl _))

def orderFromIdent (ident : Ident) : ByteOrder := if ident 5 = 1 then .little else .big

-- For a view already accepted by the dependent description, enough body bytes
-- exist for these fields; unsupported EI_DATA cannot reach this accepted view.
theorem bodyAtLeast4 (tail : Nat) (v : {v : Viewed tail // Valid tail v}) :
    4 ≤ bodyWidth tail v.val.1 := by
  rw [acceptedBodyWidth tail v]
  unfold classBodyWidth
  split <;> omega

def acceptedFields (tail : Nat) (v : {v : Viewed tail // Valid tail v}) :
    UInt16 × UInt16 × (Fin (bodyWidth tail v.val.1 - 4) → UInt8) :=
  let bodyCast : Fin (4 + (bodyWidth tail v.val.1 - 4)) → UInt8 :=
    (Equiv.arrowCongr (finCongr (by have := bodyAtLeast4 tail v; omega))
      (Equiv.refl UInt8)) v.val.2.1
  fieldInterpret (orderFromIdent v.val.1) _ bodyCast

-- Numeric field interpretation itself has both exact inverse laws.
theorem fieldsRoundtrip (order : ByteOrder) (rest : Nat) (body : Fin (4+rest) → UInt8) :
    (fieldInterpret order rest).symm (fieldInterpret order rest body) = body :=
  (fieldInterpret order rest).symm_apply_apply body

theorem fieldsValueRoundtrip (order : ByteOrder) (rest : Nat)
    (fields : UInt16 × UInt16 × (Fin rest → UInt8)) :
    fieldInterpret order rest ((fieldInterpret order rest).symm fields) = fields :=
  (fieldInterpret order rest).apply_symm_apply fields

#eval (uint16 .little (fun i => if i.val=0 then 0x34 else 0x12)).toNat
#eval (uint16 .big (fun i => if i.val=0 then 0x12 else 0x34)).toNat
#guard (uint16 .little (fun i => if i.val=0 then 0x34 else 0x12)).toNat = 4660
#guard (uint16 .big (fun i => if i.val=0 then 0x12 else 0x34)).toNat = 4660
#eval (List.finRange 2).map fun i => (uint16 .little).symm 4660 i
#eval (List.finRange 2).map fun i => (uint16 .big).symm 4660 i
#eval (uint64 .little (fun i => UInt8.ofNat (i.val+1))).toNat
#eval (uint64 .big (fun i => UInt8.ofNat (i.val+1))).toNat
#guard (uint64 .little (fun i => UInt8.ofNat (i.val+1))).toNat = 578437695752307201
#guard (uint64 .big (fun i => UInt8.ofNat (i.val+1))).toNat = 72623859790382856
#guard (List.finRange 8).all (fun i =>
  (uint64 .little).symm (uint64 .little (fun i => UInt8.ofNat (i.val+1))) i ==
    UInt8.ofNat (i.val+1))

-- The native file first passes through the existing dependent interpretation.
-- Field decoding consumes its body, not raw-file offsets in a second reader.
def inspectNativeFields (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  if h : 16 ≤ bytes.size then
    let tail := bytes.size - 16
    let wire : Wire tail := fun i => bytes[i.val]'(by
      have hi := i.isLt
      dsimp [tail] at hi
      omega)
    match read? tail wire with
    | none => IO.println "native field profile rejected"
    | some v =>
      let fields := acceptedFields tail v
      IO.println s!"native_fields: e_type={fields.1.toNat}, e_machine={fields.2.1.toNat}, retained_header_tail={bodyWidth tail v.val.1 - 4}"

#eval inspectNativeFields "/bin/ls"
#print axioms byteFin
#print axioms bigEndian
#print axioms scalar
#print axioms scalarBytesRoundtrip
#print axioms scalarValueRoundtrip
#print axioms fieldInterpret
#print axioms acceptedFields
#print axioms fieldsRoundtrip
#print axioms fieldsValueRoundtrip
end ScalarDescriptionProbe
