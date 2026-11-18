import RelocatedPrefix
import DynamicPrefixTransport
import DynamicSourceFacts

attribute [local implicit_reducible] ElfDenotation.Growth.FormatSpec.Schema.Values

namespace ElfDenotation.RelocatedTail
open Growth Growth.FormatSpec NameOnly.RuntimeCore UsefulConstruction SharedDocument
open LocalRoles RoleCore SharedFormat

/-- Extend successful fuel using the existing complete row/terminal realization law. -/
theorem extend_fuel (observed : dynamicPrefix source order offset oldFuel = .ok rows)
    (enough : rows.length < fuel) : dynamicPrefix source order offset fuel = .ok rows := by
  obtain ⟨_,stop,zero,readStop⟩ := dynamicPrefix_terminal observed
  exact dynamicPrefix_of_rows rows (dynamicPrefix_nonzero observed) enough
    (fun i => dynamicPrefix_row observed i.val i.isLt) stop zero readStop

private theorem tail_of_prefix (rows : List NameOnly.RuntimeCore.Dynamic)
    (full : dynamicPrefix source order offset (rows.length+1) = .ok rows)
    (nonempty : rows ≠ []) :
    dynamicPrefix source order (offset+16) rows.length = .ok rows.tail := by
  cases rows with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail =>
    simp only [List.length_cons,List.tail_cons] at full ⊢
    unfold dynamicPrefix at full
    cases first : ((Schema.readRow order (dynamic .elf64)
      offset).run source).value with
    | error message => simp [first,Bind.bind,Except.bind] at full
    | ok row =>
      simp only [first,Bind.bind,Except.bind] at full
      split at full
      · simp [Pure.pure,Except.pure] at full
      · cases rest : dynamicPrefix source order
          (offset+16) (tail.length+1) with
        | error message => simp [show rowSize (dynamic .elf64) = 16 from rfl,
            rest] at full
        | ok values =>
          simp only [show rowSize (dynamic .elf64) = 16 from rfl,rest,
            Pure.pure,Except.pure,Except.ok.injEq,List.cons.injEq] at full
          exact congrArg Except.ok full.2

/-- Tight source interpretation already certifies the complete shifted tail.
Fuel is the old extent capacity minus one, including its residual DT_NULL. -/
theorem source_tail (before : DirectBoundary.Boundary source)
    (leading : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true)
    (tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
      before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true) :
    dynamicPrefix source before.image.order (before.image.layout.program.offset.val+16)
      before.image.dynamic.rows.length = .ok before.image.dynamic.rows.tail := by
  obtain ⟨extent,mapped,offset,walked,_⟩ := source_dynamic_extent before
  have fields := mapExtent_fields mapped
  have sizeEq : before.image.layout.program.fileSize.val =
      (before.image.dynamic.rows.length+1)*16 := by
    have pair := tight
    simp only [FixedRootRemoval.tightExtent, Bool.and_eq_true, beq_iff_eq] at pair
    exact pair.1
  have full : dynamicPrefix source before.image.order before.image.layout.program.offset.val
      (before.image.dynamic.rows.length+1) = .ok before.image.dynamic.rows := by
    simpa [fields.2,offset,sizeEq] using walked
  apply tail_of_prefix _ full
  intro empty
  simp [empty,FixedRootRemoval.leadingPath] at leading

/-- A transported tail also succeeds at the original full extent capacity. -/
theorem tail_full_fuel (rows : List NameOnly.RuntimeCore.Dynamic)
    (transported : dynamicPrefix target order offset rows.length = .ok rows.tail) :
    dynamicPrefix target order offset (rows.length+1) = .ok rows.tail := by
  exact extend_fuel transported (by cases rows <;> simp; omega)

end ElfDenotation.RelocatedTail
