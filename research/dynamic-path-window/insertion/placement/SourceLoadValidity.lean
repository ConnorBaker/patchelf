import ScalarProgramFields
import GapLoadDesired
import GapSourceGeometry
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapLoadDesired

private theorem source_valid (before : DirectBoundary.Boundary source) :
    before.image.programs.all (fun p => p.kind.val != 1 ||
      (p.fileSize.val ≤ p.memorySize.val && p.offset.val+p.fileSize.val ≤ source.size &&
        p.address.val+p.memorySize.val ≤ 2^64)) = true := by
  have read := (source_row_stages before).2.1
  by_contra invalid
  simp only [readDynamic,ElfDenotation.require,ite_eq_right invalid,Bind.bind,Except.bind] at read
  cases read

/-- Only source numeric resources are added: the reader's complete LOAD obligations,
including the projected virtual end of the enlarged RX LOAD. -/
theorem loadDesired_valid (before : DirectBoundary.Boundary source)
    (rw rx : Program) (wi ri backing poolSize : Nat) (rwKind : rw.kind.val = 1)
    (rwAt : before.image.programs[wi]? = some rw)
    (rxAt : before.image.programs[ri]? = some rx)
    (offsetRoom : backing ≤ rw.offset.val) (addressRoom : backing ≤ rw.address.val)
    (rwWidth : rw.memorySize.val+backing < 256^8)
    (rxWidth : rx.fileSize.val+poolSize < 256^8)
    (rxFile : rx.offset.val+rx.fileSize.val+poolSize ≤ source.size)
    (rxVirtual : rx.address.val+rx.fileSize.val+poolSize ≤ 2^64) :
    ∀ item ∈ before.image.programs.zipIdx, item.1.kind.val = 1 →
      let desired := loadDesired rw rx wi ri backing poolSize item
      desired.fileSize.val ≤ desired.memorySize.val ∧
        desired.offset.val+desired.fileSize.val ≤ source.size ∧
        desired.address.val+desired.memorySize.val ≤ 2^64 := by
  intro item member load
  have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp member
  have facts := List.all_eq_true.mp (source_valid before) item.1 (List.mem_of_getElem? sourceAt)
  simp only [load,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at facts
  have rwFacts := List.all_eq_true.mp (source_valid before) rw (List.mem_of_getElem? rwAt)
  simp only [rwKind,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at rwFacts
  have sameRW (h : item.2 = wi) : item.1 = rw := by
    rw [h,rwAt] at sourceAt
    exact Option.some.inj sourceAt.symm
  have sameRX (h : item.2 = ri) : item.1 = rx := by
    rw [h,rxAt] at sourceAt
    exact Option.some.inj sourceAt.symm
  have fields := loadDesired_mapping_fields (rw := rw) (rx := rx) (wi := wi) (ri := ri)
    (backing := backing) (poolSize := poolSize) load (by omega) rxWidth
  have memory := loadDesired_memory_field (rw := rw) (rx := rx) (wi := wi) (ri := ri)
    (backing := backing) (poolSize := poolSize) load rwWidth rxWidth
  dsimp only
  rw [fields.1,fields.2.1,fields.2.2,memory]
  by_cases atRW : item.2 = wi
  · have eq := sameRW atRW
    simp only [ite_eq_left atRW]
    rw [eq] at facts
    constructor <;> omega
  · by_cases atRX : item.2 = ri
    · have eq := sameRX atRX
      simp only [ite_eq_right atRW,ite_eq_left atRX]
      rw [eq]
      exact ⟨Nat.le_refl _,by omega,by omega⟩
    · simpa only [ite_eq_right atRW,ite_eq_right atRX,and_assoc] using facts

/-- Actual emitted LOAD validity from source byte compatibility and numeric resources. -/
theorem scalar_load_valid (before : DirectBoundary.Boundary source)
    (assignments : List (Nat×Nat)) (wanted : Program × Nat → Program)
    (kinds : ∀ item ∈ before.image.programs.zipIdx, (wanted item).kind = item.1.kind)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        assignments (loadColumns true (item.1.kind.val == 1)) (wanted item))
    (resources : ∀ item ∈ before.image.programs.zipIdx, item.1.kind.val = 1 →
      (wanted item).fileSize.val ≤ (wanted item).memorySize.val ∧
      (wanted item).offset.val+(wanted item).fileSize.val ≤ source.size ∧
      (wanted item).address.val+(wanted item).memorySize.val ≤ 2^64) :
    (scalarProgramRows source before.image.order before.image.header assignments).all
      (fun p => p.kind.val != 1 ||
        (p.fileSize.val ≤ p.memorySize.val && p.offset.val+p.fileSize.val ≤ source.size &&
          p.address.val+p.memorySize.val ≤ 2^64)) = true := by
  have related := scalar_programs_load_fields before assignments wanted true kinds compatible
  have transfer {items actual} (related : List.Forall₂ (fun (item : Program × Nat) (actual : Program) =>
      actual.kind = item.1.kind ∧ (item.1.kind.val = 1 → actual.address = (wanted item).address ∧
      actual.offset = (wanted item).offset ∧ actual.fileSize = (wanted item).fileSize ∧
      (true = true → actual.memorySize = (wanted item).memorySize))) items actual) :
      (∀ item ∈ items, item.1.kind.val = 1 →
        (wanted item).fileSize.val ≤ (wanted item).memorySize.val ∧
        (wanted item).offset.val+(wanted item).fileSize.val ≤ source.size ∧
        (wanted item).address.val+(wanted item).memorySize.val ≤ 2^64) →
      actual.all (fun p => p.kind.val != 1 ||
        (p.fileSize.val ≤ p.memorySize.val && p.offset.val+p.fileSize.val ≤ source.size &&
          p.address.val+p.memorySize.val ≤ 2^64)) = true := by
    induction related with
    | nil => intro _; rfl
    | @cons item actual items actuals fields tail ih =>
      intro bounds
      simp only [List.all_cons,Bool.and_eq_true]
      refine ⟨?_,ih (fun item member => bounds item (by simp [member]))⟩
      by_cases load : item.1.kind.val = 1
      · have values := fields.2 load
        have numeric := bounds item (by simp) load
        simpa only [fields.1,load,bne_self_eq_false,Bool.false_or,values.1,values.2.1,
          values.2.2.1,values.2.2.2 rfl,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using numeric
      · simp [fields.1,load]
  exact transfer related resources
end ElfDenotation.GapInsertion
