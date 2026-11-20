import Patchelf.Elf.ClassObjects
open Patchelf.Elf
namespace Patchelf.Elf.ClassView
def oldObjectLocations (v : View) (src : ByteArray) : Except String (List ObjectLocation) := do
  let f := v.format
  let mut reads := []
  for (tab,i) in v.sections.zipIdx do
    if tab.kind != 2 && tab.kind != 11 then continue
    need (tab.file.within src.size && tab.file.len%f.symbol.size == 0 &&
      f.field src f.sectionTable (v.shBase i) .entrySize == f.symbol.size)
      "invalid symbol table in dependency spelling"
    for j in [:tab.file.len/f.symbol.size] do
      let sym := f.field src f.symbol (tab.file.pos+j*f.symbol.size)
      let len := sym .fileSize
      let index := sym .link
      if sym .info % 16 != 1 || len == 0 || index == 0 then continue
      need (index != 0xffff) "extended symbol index requires an additional section binding"
      if index ≥ 0xff00 then continue
      let some owner := v.sections[index]? | throw "invalid object section index"
      if f.field src f.sectionTable (v.shBase index) .flags &&& 2 == 0 then continue
      let addr := sym .value
      need (owner.addr ≤ addr && addr+len ≤ owner.addr+owner.file.len && addr+len ≤ 2^32)
        "object extends beyond its declared section"
      let file := if owner.kind == 8 then none else some ⟨owner.file.pos+(addr-owner.addr),len⟩
      reads := ⟨i,j,file,⟨addr,len⟩⟩ :: reads
  return reads

theorem objectLocations_same (v : View) (src : ByteArray) : objectLocations v src = oldObjectLocations v src := by
  simp [objectLocations, objectLocationsWith, oldObjectLocations, objectRows] <;> rfl
#print axioms objectLocations_same
end Patchelf.Elf.ClassView
