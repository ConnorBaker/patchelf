import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
def oldView (bs : ByteArray) : Except String View := do
  unless bs.extract 0 4 == Layout.magic && bs[6]? == some 1 do throw "invalid ELF identification"
  let some cls := bs[4]? | throw "missing EI_CLASS"
  let some order := bs[5]? | throw "missing EI_DATA"
  unless (cls == 1 || cls == 2) && (order == 1 || order == 2) do throw "unsupported ELF encoding"
  let f := Format.mk (cls == 2) (order == 2)
  let header := f.header.size
  unless header ≤ bs.size do throw "truncated ELF header"
  let read := f.field bs f.header 0
  let obj := read .kind
  unless (obj == 2 || obj == 3) && read .version == 1 do throw "wrong ELF type or version"
  let po := read .phoff
  let so := read .shoff
  let ps := read .phentsize
  let pn := read .phnum
  let ss := read .shentsize
  let sn := read .shnum
  let names := read .shstrndx
  unless read .ehsize == header && ps == f.program.size && ss == f.sectionTable.size && names < sn &&
      po + pn*ps ≤ bs.size && so + sn*ss ≤ bs.size do throw "invalid ELF header table bounds"
  let mut segments := #[]
  for i in [:pn] do
    let base := po + i*ps
    let p := f.field bs f.program base
    let flags := f.program.locate .flags base
    segments := segments.push ⟨p .kind, ⟨p .offset,p .fileSize⟩,
      p .flags, flags.pos + f.digit flags.len 0⟩
  let mut sections := #[]
  for i in [:sn] do
    let s := f.field bs f.sectionTable (so+i*ss)
    let file := Span.mk (s .offset) (s .fileSize)
    let kind := s .kind
    unless kind == 8 || file.within bs.size do throw "section outside file"
    sections := sections.push ⟨s .name,kind,file,s .address,s .link⟩
  return ⟨f,obj,names,⟨0,header⟩,⟨po,pn*ps⟩,⟨so,sn*ss⟩,sections,segments⟩

def View.oldBacking (v : View) (bs : ByteArray) (va size : Nat) : Except String Span := do
  let mut origins := #[]
  for i in [:v.segments.size] do
    let p := v.format.field bs v.format.program (v.phBase i)
    if p .kind != 1 then continue
    let covered := va ≥ p .address && va+size ≤ p .address+min (p .fileSize) (p .memorySize)
    if (Span.mk va size).overlaps ⟨p .address,p .memorySize⟩ then
      need covered "partial or zero-fill LOAD backing"
    if covered then
      let file : Span := ⟨p .offset+va-p .address,size⟩
      need (file.within bs.size) "LOAD file backing ends outside the file"
      origins := origins.push file
  let #[origin] := origins | throw "ambiguous or missing LOAD backing"
  return origin

theorem actual_view_preserved (b : ByteArray) : oldView b = view b := rfl
theorem actual_backing_preserved (v : View) (b : ByteArray) (va n : Nat) : v.oldBacking b va n = v.backing b va n := rfl
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.actual_view_preserved
#print axioms Patchelf.Elf.ClassView.actual_backing_preserved
