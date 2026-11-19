import DynamicPrefixTransport
import DynamicSourceFacts
import RootReadbackLaws
import ColumnFrame
namespace ElfDenotation.TrailingPathRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction ScheduleAudit ScheduleMaterialization

def stop (last : NameOnly.RuntimeCore.Dynamic) : NameOnly.RuntimeCore.Dynamic := (⟨0,by decide⟩,last.2)
def emit (source : Buffer) (order : ByteOrder) (base : Nat) (last : NameOnly.RuntimeCore.Dynamic)
    (fit : base+16 ≤ source.size) : Buffer :=
  eagerBuffer [(⟨16,⟨base,fit⟩,(Schema.interpret order (dynamic .elf64)).symm (stop last)⟩ : Assignment source.size)] source.bytes

def construct (source : Buffer) (before : DirectBoundary.Boundary source) : Except String Buffer := do
  let last :: reversed := before.image.dynamic.rows.reverse | throw "expected a trailing path"
  require ((last.1.val == 15 || last.1.val == 29) && reversed.all (fun row => row.1.val != 15 && row.1.val != 29))
    "expected one trailing path"
  let base := before.image.layout.program.offset.val + reversed.length*16
  if fit : base+16 ≤ source.size then return emit source before.image.order base last fit
  else throw "trailing path exceeds file"

@[simp] theorem emit_size : (emit source order base last fit).size = source.size := by
  simp [emit,eagerBuffer_eq]

theorem emit_frame (i : Nat) (outside : i < base ∨ base+16 ≤ i) :
    (emit source order base last fit).byte i = source.byte i := by
  by_cases bound : i < source.size
  · rw [emit,eagerBuffer_eq]
    have no : ¬(base ≤ i ∧ i < base+16) := by omega
    simp [Buffer.byte,bound,applyAssignments,Assignment.apply,Field.putBytes,no]
  · simp [Buffer.byte,bound]

/-- The stop is emitted through the same actual row inverse and row reader. -/
theorem emit_stop : ((Schema.readRow order (dynamic .elf64) base).run (emit source order base last fit)).value = .ok (stop last) := by
  apply rowDemand_readback_compatible order (dynamic .elf64) base (stop last)
    (⟨16,⟨base,fit⟩,(Schema.interpret order (dynamic .elf64)).symm (stop last)⟩ : Assignment source.size)
  · simp only [rowDemand,wireDemand,show rowSize (dynamic .elf64) = 16 from rfl,dite_eq_left fit]
    rfl
  · simp
  · simp

/-- Though emitted as one typed row, only the eight-byte tag column can change.
The residual word is preserved even when it aliases another reader's support. -/
theorem emit_tag_frame (observed : ((Schema.readRow order (dynamic .elf64) base).run source).value = .ok last)
    (i : Nat) (outside : i < base ∨ base+8 ≤ i) :
    (emit source order base last fit).byte i = source.byte i := by
  by_cases whole : i < base ∨ base+16 ≤ i
  · exact emit_frame i whole
  · have bounds : base ≤ i ∧ i < base+16 := by omega
    let j : Fin 16 := ⟨i-base,by omega⟩
    have position : base+j.val = i := by dsimp [j]; omega
    have fresh := (source_row_wire (emit source order base last fit) order (dynamic .elf64) base
      (stop last) emit_stop).2 j
    have old := (source_row_wire source order (dynamic .elf64) base last observed).2 j
    have same := WholeRootIntegration.ColumnFrame.wire_frame order (dynamic .elf64) (fun n => n == 0)
      last (stop last) (by simp [dynamic,wordBytes,WholeRootIntegration.ColumnFrame.Agree,stop]) j
      (by simp [WholeRootIntegration.ColumnFrame.Outside,dynamic,wordBytes]; dsimp [j]; omega)
    rw [position] at fresh old
    exact fresh.symm.trans (same.trans old)

/-- Actual downstream selector projection forgets a removed unrelated occurrence. -/
theorem selector_without_last (kept : List NameOnly.RuntimeCore.Dynamic) (last : NameOnly.RuntimeCore.Dynamic)
    (different : last.1.val ≠ wanted) :
    selector (kept ++ [last]) wanted = selector kept wanted := by
  simp [selector,List.filter_append,different]

/-- Actual relocation-window discovery is insensitive to the trailing path row;
its selected queries are unchanged, rather than compared as raw row lists. -/
theorem opaque_without_last (source : Buffer) (programs : List Program)
    (kept : List NameOnly.RuntimeCore.Dynamic) (last : NameOnly.RuntimeCore.Dynamic)
    (path : last.1.val = 15 ∨ last.1.val = 29) :
    RoleCore.opaqueRanges source programs (kept ++ [last]) = RoleCore.opaqueRanges source programs kept := by
  have query (tag : Nat) (away : tag ≠ 15 ∧ tag ≠ 29) :
      selector (kept ++ [last]) tag = selector kept tag :=
    selector_without_last kept last (by rcases path with h | h <;> omega)
  simp only [RoleCore.opaqueRanges,List.mapM_cons,List.mapM_nil]
  rw [query 7 (by decide),query 8 (by decide),query 17 (by decide),query 18 (by decide),
    query 36 (by decide),query 35 (by decide),query 23 (by decide),query 2 (by decide)]

/-- Applicability is a strict source order/profile condition, not a target check. -/
structure SourceProfile (before : DirectBoundary.Boundary source) : Prop where
  trailing : ∃ kept last, before.image.dynamic.rows = kept ++ [last] ∧
    (last.1.val = 15 ∨ last.1.val = 29) ∧
    ∀ row ∈ kept, row.1.val ≠ 15 ∧ row.1.val ≠ 29

/-- Source interpretation supplies the old last row's physical bound. -/
theorem construct_success (before : DirectBoundary.Boundary source) (profile : SourceProfile before) :
    ∃ target, construct source before = .ok target ∧ target.size = source.size := by
  obtain ⟨kept,last,rows,path,others⟩ := profile.trailing
  obtain ⟨_,walked⟩ := source_dynamic_prefix before
  have inside : kept.length < before.image.dynamic.rows.length := by simp [rows]
  have read := dynamicPrefix_row walked kept.length inside
  have fit := (source_row_wire source _ _ _ _ read).1
  have fitting : before.image.layout.program.offset.val+kept.length*16+16 ≤ source.size := fit
  refine ⟨emit source before.image.order (before.image.layout.program.offset.val+kept.length*16) last fitting, ?_, by simp⟩
  have all : kept.reverse.all (fun row => row.1.val != 15 && row.1.val != 29) = true := by
    simp only [List.all_eq_true,List.mem_reverse,Bool.and_eq_true,bne_iff_ne]
    exact others
  simp only [construct,rows,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    List.length_reverse,all]
  rcases path with path | path <;> simp [path,require,fitting,Pure.pure,Except.pure,Bind.bind,Except.bind]

/-- Actual unchanged kept-row reads replay their tracked supports; only the old
last path row becomes the new stop. No moved-row or old terminal replay is used. -/
theorem emit_kept (before : DirectBoundary.Boundary source) (kept : List NameOnly.RuntimeCore.Dynamic) (last : NameOnly.RuntimeCore.Dynamic)
    (rows : before.image.dynamic.rows = kept ++ [last])
    (fit : before.image.layout.program.offset.val+kept.length*16+16 ≤ source.size)
    (fuel : Nat) (enough : kept.length < fuel) :
    dynamicPrefix (emit source before.image.order (before.image.layout.program.offset.val+kept.length*16) last fit)
      before.image.order before.image.layout.program.offset.val fuel = .ok kept := by
  obtain ⟨_,walked⟩ := source_dynamic_prefix before
  have nonzero := dynamicPrefix_nonzero walked
  apply dynamicPrefix_of_rows (stop := stop last) kept (fun r member => nonzero r (by rw [rows]; simp [member])) enough
  · intro i
    have inside : i.val < before.image.dynamic.rows.length := by rw [rows,List.length_append,List.length_singleton]; omega
    have read := dynamicPrefix_row walked i.val inside
    have row : before.image.dynamic.rows[i.val] = kept[i.val] := by simp [rows,List.getElem_append_left i.isLt]
    rw [row] at read
    have replay := (Schema.readRow before.image.order (dynamic .elf64)
      (before.image.layout.program.offset.val+i.val*16)).replay source
      (emit source before.image.order (before.image.layout.program.offset.val+kept.length*16) last fit)
      kept[i.val] read (by simp) (by
        intro j member
        have bounds := Schema.readRow_support before.image.order (dynamic .elf64)
          (before.image.layout.program.offset.val+i.val*16) source j member
        symm
        apply emit_frame
        left
        have := i.isLt
        change _ ≤ j ∧ j < _+16 at bounds
        omega)
    exact congrArg Outcome.value replay |>.trans read
  · rfl
  · exact emit_stop
end ElfDenotation.TrailingPathRemoval
