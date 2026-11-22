import Fitted
open Patchelf Elf ClassView CLI MappedPathSet
namespace FittedBits

/-- Use the original slot's actual selected capacity, observable intervals and checked mode edit. -/
def fromSource (b raw : ByteArray) (mask : UInt8) : Except String ByteArray := do
  let some source ← pathNameSource b | throw "missing path roles"
  let (role,area) :: _ ← pools b source | throw "missing source pool"
  let [(_,off)] := (role.rows.filter fun row => pathTag row.1).toList | throw "expected one original path"
  let some old := (StringTable.mk role.pool).lookup off | throw "unreadable old path"
  let slot ← versionSlot b area off old raw
  let (_,atFile) ← operandSite b
  let i := atFile-slot.span.pos
  need (slot.span.pos+raw.size < atFile && i < old.size) "outside original fitted suffix"
  let some first := slot.bytes[i]? | throw "missing proposed padding"
  let some original := b[atFile]? | throw "missing original operand"
  let x := choose original first mask
  let solved := slot.bytes.set! i x
  need (decide (StoredNeeded.Licensed b [(slot.span,solved)] slot.reads)) "conflicting slot reads"
  let mut tables := source.linked.toList.map (fun r => (r,r.extent))
  for (_,roles) in source.worlds do
    for r in roles do
      tables := (r,← source.view.runtimeOrigin (some r.layers) b r.extent.pos r.extent.len)::tables
  let frames := (← prepare b source 29 false).reads ++ (← versionResources b source)
  writeVersionMode b source area slot.span solved tables (slot.reads ++ frames) 29
end FittedBits
