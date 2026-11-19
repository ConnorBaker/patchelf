import GapInsertion
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe

def scalarPut (order : ByteOrder) (off value : Nat) (bytes : Nat → UInt8) : Nat → UInt8 :=
  fun point => if h : off ≤ point ∧ point < off+8 then
    (scalar64 order).symm (UInt64.ofNat value) ⟨point-off,by omega⟩ else bytes point

def scalarOverlay (order : ByteOrder) : List (Nat×Nat) → (Nat → UInt8) → Nat → UInt8
  | [], bytes => bytes
  | (off,value)::rest, bytes => scalarOverlay order rest (scalarPut order off value bytes)

theorem scalarOverlay_eq {fields : List (Assignment n)}
    (resources : ∀ pair ∈ assignments, pair.2 < 2^64 ∧ pair.1+8 ≤ n)
    (built : assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand n off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok fields)
    (same : ∀ i : Fin n, bytes i = initial i.val) :
    ∀ i, applyAssignments fields bytes i = scalarOverlay order assignments initial i.val := by
  have relation := List.mapM_eq_ok_iff_forall₂.mp built
  induction relation generalizing bytes initial with
  | nil => exact same
  | @cons pair write rest writes head tail ih =>
    obtain ⟨off,value⟩ := pair
    have bound := resources (off,value) (by simp)
    simp only [require,bound.1,Bind.bind,Except.bind,wireDemand,bound.2,↓reduceDIte] at head
    cases head
    apply ih (fun p member => resources p (by simp [member])) (List.mapM_eq_ok_iff_forall₂.mpr tail)
    intro i
    simp only [Assignment.apply,Field.putBytes,scalarPut]
    split <;> simp_all

theorem scalarOverlay_at (compatible : ∀ pair ∈ assignments, ∀ i : Fin 8,
    pair.1+i.val=point → (scalar64 order).symm (UInt64.ofNat pair.2) i = value)
    (seed : initial point = value) : scalarOverlay order assignments initial point = value := by
  induction assignments generalizing initial with
  | nil => exact seed
  | cons pair rest ih =>
    apply ih (fun p member => compatible p (by simp [member]))
    dsimp only [scalarPut]
    split
    next inside =>
      exact compatible pair (by simp) ⟨point-pair.1,by omega⟩ (by dsimp; omega)
    next => exact seed
end ElfDenotation.GapInsertion
