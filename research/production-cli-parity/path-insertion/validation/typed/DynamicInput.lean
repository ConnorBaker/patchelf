import StageAcceptance
import DynamicRows
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView SourceStage

/-- These final resources are read from the original DYNAMIC section and
its physical spare row. The raw and typed readers must address the same
section and agree on the number of active pre-terminator entries. -/
structure DynamicInput (i : TypedInput src s) (force : Bool) (old : Array (Nat × Nat)) : Prop where
  source : RowSource i.v src i.p old
  count : i.pre.size = old.size
  offset : i.p.dynamic.pos = (wireSection src i.h i.g.dynamic).offset.val
  length : i.p.dynamic.len = (wireSection src i.h i.g.dynamic).size.val
  clear : Apart i.p.dynamic ⟨i.p.off,i.payload.size⟩
  spare : i.v.format.checkSpare src i.p.dynamic i.pre.size = .ok ()
  oldSize : i.p.oldSize = i.str.bytes.size
  tag : i.p.tag = if force then 15 else 29

end Patchelf.Research.ProductionInsertion
