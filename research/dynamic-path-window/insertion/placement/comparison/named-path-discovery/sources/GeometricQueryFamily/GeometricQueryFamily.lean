import SourceWriteMask
import SourceProgramReadback
namespace ElfDenotation.GeometricQueryFamily
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument
open UsefulConstruction ScheduleAudit ScheduleMaterialization FinalWriter GapInsertion WholeRootIntegration.ColumnFrame

def queries (h : HeaderValues .elf64) : List (Nat × Nat) :=
  (0,64) :: (List.range h.phnum.val).flatMap fun i =>
    [(h.phoff.val+i*56,4),(h.phoff.val+i*56+16,8)]

def clear (h : HeaderValues .elf64) (off width : Nat) : Bool :=
  (queries h).all fun q => apart off width q.1 q.2

theorem last_none (writes : List (Assignment n))
    (separated : ∀ w ∈ writes, apart w.field.offset w.width base width = true)
    (point : Fin n)
    (inside : base ≤ point.val ∧ point.val < base+width) : lastWrite writes point = none := by
  simp only [lastWrite,List.findSomeRev?_eq_findSome?_reverse,List.findSome?_eq_none_iff,List.mem_reverse]
  intro w member
  have disjoint := separated w member
  unfold apart at disjoint
  simp only [decide_eq_true_eq] at disjoint
  unfold valueAt
  apply dite_eq_right
  omega

private theorem observed_column (dynamic : Bool) (j : Fin 56)
    (outside : Outside (program .elf64) (SelectedSuffix.columns dynamic) j.val) :
    j.val < 4 ∨ (16 ≤ j.val ∧ j.val < 24) := by
  cases dynamic <;> simp [Outside,program,wordBytes,SelectedSuffix.columns] at outside <;> omega

theorem suffix_mask (order : ByteOrder) (h : HeaderValues .elf64) (initial : Bytes n)
    (suffix : List (Assignment n)) (fits : h.phoff.val+h.phnum.val*56 ≤ n)
    (separated : ∀ w ∈ suffix, clear h w.field.offset w.width = true) :
    SelectedSuffix.compatible? order h initial suffix fits = true := by
  apply SelectedSuffix.compatible?_iff.mpr
  intro i hi j outside
  have small := observed_column _ j outside
  rcases small with small | small
  · have member : (h.phoff.val+i*56,4) ∈ queries h := by
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩)
    rw [last_none suffix (fun w hw => List.all_eq_true.mp (separated w hw) _ member) _ (by dsimp only; omega)]
    rfl
  · have member : (h.phoff.val+i*56+16,8) ∈ queries h := by
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩)
    rw [last_none suffix (fun w hw => List.all_eq_true.mp (separated w hw) _ member) _ (by dsimp only; omega)]
    rfl

theorem header_mask (before : DirectBoundary.Boundary source) (writes : List (Assignment source.size))
    (separated : ∀ w ∈ writes, apart w.field.offset w.width 0 64 = true) :
    TypedGapInsertion.headerMask? before writes = true := by
  apply TypedGapInsertion.headerMask?_iff.mpr
  intro i
  rw [last_none writes separated _ (by dsimp only; exact ⟨Nat.zero_le _,i.isLt⟩)]
  rfl

theorem clear_subspan (whole : clear h base size = true)
    (within : base ≤ off ∧ off+width ≤ base+size) : clear h off width = true := by
  apply List.all_eq_true.mpr
  intro q member
  have separate := List.all_eq_true.mp whole q member
  simp only [apart,decide_eq_true_eq] at separate ⊢
  omega

theorem row_footprint
    (built : rowDemands n order schema base rows = .ok writes)
    : ∀ w ∈ writes, base ≤ w.field.offset ∧ w.field.offset+w.width ≤ base+rows.length*rowSize schema := by
  have related := List.mapM_eq_ok_iff_forall₂.mp built
  intro w member
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
  have left : i < rows.zipIdx.length := by rw [related.length_eq]; exact hi
  have coordinate := UsefulConstruction.row_fields (related.get left hi)
  simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add] at coordinate
  rw [coordinate.1,coordinate.2]
  have index : i < rows.length := by simpa only [List.length_zipIdx] using left
  have scaled := Nat.mul_le_mul_right (rowSize schema) (show i+1 ≤ rows.length by omega)
  rw [Nat.add_mul,Nat.one_mul] at scaled
  omega

theorem row_writes_clear (built : rowDemands n order schema base rows = .ok writes)
    (whole : clear h base (rows.length*rowSize schema) = true) :
    ∀ w ∈ writes, clear h w.field.offset w.width = true :=
  fun w hw => clear_subspan whole (row_footprint built w hw)

theorem scalar_writes_clear (pairs : List (Nat × Nat)) (writes : List (Assignment n))
    (built : pairs.mapM (fun (off,value) => wireDemand n off 8
      ((scalar64 order).symm (UInt64.ofNat value))) = .ok writes)
    (geometry : ∀ pair ∈ pairs, clear h pair.1 8 = true) :
    ∀ w ∈ writes, clear h w.field.offset w.width = true := by
  have related := List.mapM_eq_ok_iff_forall₂.mp built
  intro w member
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
  have left : i < pairs.length := by rw [related.length_eq]; exact hi
  have observed := related.get left hi
  have separate := geometry pairs[i] (List.getElem_mem left)
  simp only [List.get_eq_getElem] at observed
  unfold wireDemand at observed
  split at observed
  · have eq := Except.ok.inj observed
    rw [← eq]
    exact separate
  · cases observed

/-- A source-coordinate family; payload values are unrestricted. -/
theorem source_masks (before : DirectBoundary.Boundary source)
    (pairs : List (Nat × Nat)) (programs : List Program) (entries : List (Schema.Values (dynamic .elf64)))
    (poolBytes : Bytes poolSize) (pht post rows : List (Assignment source.size)) (pool : Assignment source.size)
    (phtBuilt : rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
      (programs.map (programValuesEquiv .elf64).symm) = .ok pht)
    (postBuilt : pairs.mapM (fun (off,value) => wireDemand source.size off 8
      ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok post)
    (rowsBuilt : rowDemands source.size before.image.order (dynamic .elf64) dynamicOffset entries = .ok rows)
    (poolBuilt : wireDemand source.size poolOffset poolSize poolBytes = .ok pool)
    (afterHeader : 64 ≤ before.image.header.phoff.val)
    (scalarGeometry : ∀ pair ∈ pairs, clear before.image.header pair.1 8 = true)
    (dynamicGeometry : clear before.image.header dynamicOffset (entries.length*16) = true)
    (poolGeometry : clear before.image.header poolOffset poolSize = true) :
    let suffix := post ++ (rows ++ [pool])
    TypedGapInsertion.headerMask? before (pht ++ suffix) = true ∧
      SelectedSuffix.compatible? before.image.order before.image.header
        (applyAssignments pht (fun i => source.byte i.val)) suffix
        (ProgramTableMeaning.runtime_table_fits (source_row_stages before).1) = true := by
  intro suffix
  have postClear := scalar_writes_clear pairs post postBuilt scalarGeometry
  have rowsClear := row_writes_clear rowsBuilt dynamicGeometry
  have poolClear : clear before.image.header pool.field.offset pool.width = true := by
    unfold wireDemand at poolBuilt
    split at poolBuilt <;> cases poolBuilt
    exact poolGeometry
  have suffixClear : ∀ w ∈ suffix, clear before.image.header w.field.offset w.width = true := by
    intro w member
    simp only [suffix,List.mem_append,List.mem_singleton] at member
    rcases member with member | member | rfl
    · exact postClear w member
    · exact rowsClear w member
    · exact poolClear
  constructor
  · apply header_mask
    intro w member
    rcases List.mem_append.mp member with member | member
    · have point := row_footprint phtBuilt w member
      simp only [apart,decide_eq_true_eq]
      omega
    · exact List.all_eq_true.mp (suffixClear w member) (0,64) (by simp [queries])
  · exact suffix_mask _ _ _ _ _ suffixClear
end ElfDenotation.GeometricQueryFamily
