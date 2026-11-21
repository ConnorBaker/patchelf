import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView StoredNeeded I386Image
namespace OrderedAdd
private def oldAnchor (src : ByteArray) : Option Anchor := do
  let v ← (view src).toOption
  guard (v.objType==2 && v.linuxI386 src)
  let ls ← v.i386Pages src
  let dyn ← (v.section src ".dynamic").toOption
  let origins ← (v.i386ProgramRoles src ls).toOption
  let q : Span := ⟨dyn.addr,dyn.file.len⟩
  guard (!origins.isEmpty && origins.all (fun origin => v.dynamicExtents src origin == #[q]))
  let names ← (fixedRefs v src ls q (· == 1)).toOption
  guard ((← (v.dynamicStrings src (· == 1)).toOption) == names)
  return ⟨q,names⟩

private def oldCursor (src : ByteArray) : Option Span := do
  let v ← (view src).toOption
  guard (v.objType == 2 && v.linuxI386 src)
  let ls ← v.i386Pages src
  let dyn ← (v.section src ".dynamic").toOption
  let q : Span := ⟨dyn.addr,dyn.file.len⟩
  let origins ← (v.i386ProgramRoles src ls).toOption
  guard (!origins.isEmpty && origins.all (fun o => v.dynamicExtents src o == #[q]))
  let prog := fun i => v.format.field src v.format.program (v.phBase i)
  let owners := (Array.range v.segments.size).filter fun i =>
    let p := prog i
    p .kind == 1 && p .flags == 6 && p .offset < dyn.file.pos &&
    p .offset+p .fileSize == dyn.file.pos+dyn.file.len && p .address+dyn.file.pos-p .offset == dyn.addr
  let #[i] := owners | none
  let r := prog i
  guard ((Array.range v.segments.size).any fun j =>
    let p := prog j
    p .kind == 0x6474e552 && [.offset,.address,.fileSize,.memorySize].all (fun k => p k == r k))
  return ⟨r .address,dyn.addr-r .address⟩

theorem anchor_same (src : ByteArray) : sourceAnchor src = oldAnchor src := by rfl
theorem cursor_same (src : ByteArray) : dependencyCursor src = oldCursor src := by rfl
end OrderedAdd
