import SharedDynamicFormat
import ColumnFrame
import ProgramTableMeaning
namespace ElfDenotation.RuntimeTrailingRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
open SharedDynamicFormat

def owners := [poolOwner,versionOwner]
def retained (row : NameOnly.RuntimeCore.Dynamic) : Bool := row.1.val != 15 && row.1.val != 29

def runtime (source : Buffer) := do
  let (order,h) ← runtimeHeader source
  let programs ← readPrograms source order h
  SharedDynamicFormat.decode owners source order programs

def stop (last : NameOnly.RuntimeCore.Dynamic) : NameOnly.RuntimeCore.Dynamic := (⟨0,by decide⟩,last.2)
def emit (source : Buffer) (order : ByteOrder) (base : Nat) (last : NameOnly.RuntimeCore.Dynamic)
    (fit : base+16 ≤ source.size) : Buffer :=
  (⟨base⟩ : Span 16).update source fit ((Schema.interpret order (dynamic .elf64)).symm (stop last))

def Apart (a n b m : Nat) : Prop := a+n ≤ b ∨ b+m ≤ a
instance : Decidable (Apart a n b m) := by unfold Apart; infer_instance

def remove (source : Buffer) : Except String Buffer := do
  let (order,h) ← runtimeHeader source
  let programs ← readPrograms source order h
  let payload ← SharedDynamicFormat.decode owners source order programs
  let [owner] := programs.filter (fun p => p.kind.val == 2) | throw "expected one runtime DYNAMIC"
  let last :: rest := payload.rows.reverse | throw "expected a trailing path"
  require ((last.1.val == 15 || last.1.val == 29) && rest.all retained) "expected one trailing path"
  let base := owner.offset.val+rest.length*16
  require (decide (64 ≤ base ∧ Apart h.phoff.val (h.phnum.val*56) base 8 ∧
    Apart payload.pool.offset payload.pool.size base 8)) "path tag overlaps runtime readers"
  if fit : base+16 ≤ source.size then return emit source order base last fit
  else throw "trailing path is outside source"

@[simp] theorem emit_size : (emit source order base last fit).size = source.size := rfl

theorem row_wire (read : ((Schema.readRow order schema base).run source).value = .ok row) :
    base+rowSize schema ≤ source.size ∧
    ∀ j : Fin (rowSize schema), (Schema.interpret order schema).symm row j = source.byte (base+j.val) := by
  by_cases fits : (⟨base⟩ : Span (rowSize schema)).Fits source
  · have observed := GrowRead.readSpan_field (⟨base⟩ : Span (rowSize schema)) source fits
    simp only [Schema.readRow,GrowRead.value_bind_def,GrowRead.value_pure_instance,observed,
      Bind.bind,Except.bind,Except.ok.injEq] at read
    subst row
    refine ⟨fits,?_⟩
    intro j
    rw [Schema.wire_roundtrip]
    have inside : base+j.val < source.size := by have := j.isLt; dsimp [Span.Fits] at fits; omega
    simp [Span.field,Field.getBytes,Field.index,Buffer.byte,inside]
  · simp [Schema.readRow,GrowRead.value_bind_def,GrowRead.readSpan,fits,Bind.bind,Except.bind] at read

theorem emit_stop : ((Schema.readRow order (dynamic .elf64) base).run
    (emit source order base last fit)).value = .ok (stop last) :=
  Schema.readRow_update order (dynamic .elf64) source ⟨base⟩ fit (stop last)

theorem emit_frame (i : Nat) (outside : i < base ∨ base+16 ≤ i) :
    (emit source order base last fit).byte i = source.byte i := by
  by_cases bound : i < source.size
  · simp [emit,Span.update,Buffer.byte,bound,Span.field,Field.putBytes,show ¬(base ≤ i ∧ i < base+16) by omega]
  · simp [Buffer.byte,bound]

theorem emit_tag_frame (observed : ((Schema.readRow order (dynamic .elf64) base).run source).value = .ok last)
    (i : Nat) (outside : i < base ∨ base+8 ≤ i) :
    (emit source order base last fit).byte i = source.byte i := by
  by_cases whole : i < base ∨ base+16 ≤ i
  · exact emit_frame i whole
  · have bounds : base ≤ i ∧ i < base+16 := by omega
    let j : Fin 16 := ⟨i-base,by omega⟩
    have position : base+j.val=i := by dsimp [j]; omega
    have fresh := (row_wire (source := emit source order base last fit) emit_stop).2 j
    have old := (row_wire observed).2 j
    have same := WholeRootIntegration.ColumnFrame.wire_frame order (dynamic .elf64) (fun n => n == 0)
      last (stop last) (by simp [dynamic,wordBytes,WholeRootIntegration.ColumnFrame.Agree,stop]) j
      (by simp [WholeRootIntegration.ColumnFrame.Outside,dynamic,wordBytes]; dsimp [j]; omega)
    rw [position] at fresh old
    exact fresh.symm.trans (same.trans old)
end ElfDenotation.RuntimeTrailingRemoval
