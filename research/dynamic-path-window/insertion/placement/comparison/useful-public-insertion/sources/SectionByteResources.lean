import NamedSectionTable
import NamedPayloadSchedule
import GeometricQueryFamily
import ScalarProgramFields
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion
open TypedGapInsertion

/-- A scalar patch may intersect an elected byte only if it supplies that byte's
declared value. A change from the old byte requires a covering source reference. -/
def licensed (order : ByteOrder) (pairs : List (Nat × Nat)) (sourceByte wanted : UInt8)
    (point : Nat) : Bool :=
  (pairs.all fun (off,value) => if h : off ≤ point ∧ point < off+8 then
    (scalar64 order).symm (UInt64.ofNat value) ⟨point-off,by omega⟩ == wanted else true) &&
  (sourceByte == wanted || pairs.any fun pair => decide (pair.1 ≤ point ∧ point < pair.1+8))

theorem overlay_licensed (order : ByteOrder) (pairs : List (Nat × Nat)) (initial : Nat → UInt8)
    (ok : licensed order pairs (initial point) wanted point = true) :
    scalarOverlay order pairs initial point = wanted := by
  simp only [licensed,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨agree,covered⟩ := ok
  apply scalarOverlay_of_compatible
  · rintro ⟨off,value⟩ member k coord
    have hit : off ≤ point ∧ point < off+8 := by have := k.isLt; omega
    have eq := List.all_eq_true.mp agree (off,value) member
    change (if h : off ≤ point ∧ point < off+8 then _ else true) = true at eq
    rw [dite_eq_left hit] at eq
    have arg : k = ⟨point-off,by omega⟩ := Fin.ext (by dsimp; omega)
    exact arg ▸ eq_of_beq eq
  · intro none
    rcases covered with h|h
    · exact eq_of_beq h
    · obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp h
      exact False.elim (none p hp (of_decide_eq_true hit))

/-- The three variable-size intervals describe the entire non-scalar writer.
They must miss the elected coordinate. Their contents are unrestricted. -/
def missing (base width point : Nat) : Bool := decide (point < base ∨ base+width ≤ point)

private theorem skip (writes : List (Assignment n)) (init : Bytes n) (point : Fin n)
    (clear : ∀w ∈ writes, point.val < w.field.offset ∨ w.field.offset+w.width ≤ point.val) :
    applyAssignments writes init point = init point := by
  rw [FinalWriter.apply_last,GeometricQueryFamily.last_none writes (base:=point.val) (width:=1) (by
    intro w mem
    have := clear w mem
    simp only [apart,decide_eq_true_eq]
    omega) point (by omega)]
  rfl

theorem point_license (source : Buffer) (order : ByteOrder)
    (pairs : List (Nat×Nat)) (programs : List (Schema.Values (program .elf64)))
    (entries : List (Schema.Values (dynamic .elf64))) (poolBytes : Bytes poolSize)
    (pht post rows : List (Assignment source.size)) (pool : Assignment source.size)
    (phtEq : rowDemands source.size order (program .elf64) phoff programs = .ok pht)
    (postEq : pairs.mapM (fun (off,value) => wireDemand source.size off 8
      ((scalar64 order).symm (UInt64.ofNat value))) = .ok post)
    (rowsEq : rowDemands source.size order (dynamic .elf64) dynOff entries = .ok rows)
    (poolEq : wireDemand source.size poolOff poolSize poolBytes = .ok pool)
    (resources : ∀ p ∈ pairs, p.2 < 2^64 ∧ p.1+8 ≤ source.size)
    (inside : point < source.size)
    (freePht : missing phoff (programs.length*56) point = true)
    (freeDyn : missing dynOff (entries.length*16) point = true)
    (freePool : missing poolOff poolSize point = true)
    (bytes : licensed order pairs (source.byte point) wanted point = true) :
    wordAt source ⟨pht,post++(rows++[pool])⟩ point = wanted := by
  let idx : Fin source.size := ⟨point,inside⟩
  have prefixClear : ∀ w ∈ pht, point < w.field.offset ∨ w.field.offset+w.width ≤ point := by
    intro w mem
    have b := GeometricQueryFamily.row_footprint phtEq w mem
    change phoff ≤ w.field.offset ∧ w.field.offset+w.width ≤ phoff+programs.length*56 at b
    have c := of_decide_eq_true freePht
    omega
  have lastClear : ∀ w ∈ rows++[pool], point < w.field.offset ∨ w.field.offset+w.width ≤ point := by
    intro w mem
    rcases List.mem_append.mp mem with member|member
    · have b := GeometricQueryFamily.row_footprint rowsEq w member
      change dynOff ≤ w.field.offset ∧ w.field.offset+w.width ≤ dynOff+entries.length*16 at b
      have c := of_decide_eq_true freeDyn
      omega
    · obtain rfl := List.mem_singleton.mp member
      unfold wireDemand at poolEq
      split at poolEq <;> cases poolEq
      exact of_decide_eq_true freePool
  let seed := applyAssignments pht (fun i => source.byte i.val)
  have atPoint : seed idx = source.byte point := skip _ _ idx prefixClear
  have actual : pairs.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok post := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    have rel := List.mapM_eq_ok_iff_forall₂.mp postEq
    apply List.forall₂_iff_get.mpr
    refine ⟨rel.length_eq,?_⟩
    intro i hi hj
    have known := rel.get hi hj
    have fit := (resources _ (List.get_mem pairs ⟨i,hi⟩)).1
    cases h : pairs.get ⟨i,hi⟩ with
    | mk off value =>
      rw [h] at known fit
      simpa only [require,fit,decide_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure] using known
  let initial := fun k => if h : k < source.size then seed ⟨k,h⟩ else 0
  have lift := scalarOverlay_eq resources actual (bytes:=seed) (initial:=initial)
    (fun i => by simp [initial,i.isLt]) idx
  rw [←emit_wordAt,ProgramSchedule.emit,eagerBuffer_eq]
  simp only [Buffer.byte,inside,↓reduceDIte]
  rw [applyAssignments_append,applyAssignments_append]
  change applyAssignments (rows++[pool]) (applyAssignments post seed) idx = wanted
  rw [skip _ _ idx lastClear,lift]
  apply overlay_licensed
  simpa only [initial,idx,inside,↓reduceDIte,atPoint] using bytes
end ElfDenotation.NamedSectionTable
