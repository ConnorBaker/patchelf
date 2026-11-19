import SectionWireLanes
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore SectionVersions SharedDocument
open SharedFormat ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion TypedGapInsertion

/-- The identity of the source scalar word serving this position, if demanded. -/
def laneAt (base : Nat) (loc : Location) (j : Fin 64) : Option (Nat × Nat) :=
  if 16 ≤ j.val ∧ j.val < 24 then some (base+16,loc.address)
  else if 24 ≤ j.val ∧ j.val < 32 then some (base+24,loc.offset)
  else if 32 ≤ j.val ∧ j.val < 40 then some (base+32,loc.size)
  else none

def rowLane (base i di pi : Nat) (d p : Location) (j : Fin 64) :=
  if i = di then laneAt base d j else if i = pi then laneAt base p j else none

def covers (q : Nat) (pair : Nat × Nat) : Bool := decide (pair.1 ≤ q ∧ q < pair.1+8)

def coversRole (pairs : List (Nat × Nat)) (q : Nat) (role : Option (Nat × Nat)) : Bool :=
  (pairs.all fun pair => !(covers q pair) || some pair == role) &&
    role.all (fun pair => covers q pair && pairs.contains pair)

def demandByte (order : ByteOrder) (initial : UInt8) (q : Nat) : Option (Nat × Nat) → UInt8
  | none => initial
  | some (off,v) => (scalar64 order).symm (UInt64.ofNat v) (Fin.ofNat 8 (q-off))

theorem licensed_of_coversRole (order : ByteOrder) (initial : UInt8) (pairs : List (Nat×Nat))
    (role : Option (Nat × Nat)) (verified : coversRole pairs q role = true) :
    licensed order pairs initial (demandByte order initial q role) q = true := by
  simp only [coversRole,Bool.and_eq_true] at verified
  obtain ⟨valid,existsRole⟩ := verified
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨off,v⟩ mem
    dsimp
    split
    next hit =>
      have member := List.all_eq_true.mp valid _ mem
      simp [covers,hit] at member
      subst role
      apply beq_iff_eq.mpr
      apply congrArg ((scalar64 order).symm (UInt64.ofNat v))
      apply Fin.ext
      change q-off = (q-off)%8
      omega
    next => rfl
  · cases role with
    | none => simp [demandByte]
    | some pair =>
      simp only [Option.all,Bool.and_eq_true,List.contains_iff_mem] at existsRole
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨pair,existsRole.2,existsRole.1⟩))

theorem lane_at_byte (order : ByteOrder) (r : Section) (base : Nat) (l : Location) (j : Fin 64) :
    demandByte order (sectionWire order r j) (base+j.val) (laneAt base l j) =
      ownedWire order r l j := by
  unfold ownedWire laneAt
  split <;> rename_i h
  · apply congrArg ((scalar64 order).symm (UInt64.ofNat l.address))
    apply Fin.ext
    change ((base+j.val)-(base+16))%8 = j.val-16
    omega
  · split <;> rename_i h'
    · apply congrArg ((scalar64 order).symm (UInt64.ofNat l.offset))
      apply Fin.ext
      change ((base+j.val)-(base+24))%8 = j.val-24
      omega
    · split <;> rename_i h''
      · apply congrArg ((scalar64 order).symm (UInt64.ofNat l.size))
        apply Fin.ext
        change ((base+j.val)-(base+32))%8 = j.val-32
        omega
      · rfl

theorem row_lane_wire (order : ByteOrder) (r : Section) (base i di pi : Nat) (d p : Location) (j : Fin 64) :
    demandByte order (sectionWire order r j) (base+j.val) (rowLane base i di pi d p j) =
      sectionWire order (placedRow di pi d p (r,i)) j := by
  simp only [rowLane,placedRow]
  split
  · rw [lane_at_byte,sectionWire_placed]
  · split
    · rw [lane_at_byte,sectionWire_placed]
    · rfl
end ElfDenotation.NamedSectionTable
