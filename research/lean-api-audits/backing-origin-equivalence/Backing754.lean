import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
def View.backingWith754 (v : View) (fileSize : Nat) (program : Nat → Slot → Nat)
    (va size : Nat) : Except String Span := do
  let mut origins := #[]
  for i in [:v.segments.size] do
    let p := program i
    if p .kind != 1 then continue
    let covered := va ≥ p .address && va+size ≤ p .address+min (p .fileSize) (p .memorySize)
    if (Span.mk va size).overlaps ⟨p .address,p .memorySize⟩ then
      need covered "partial or zero-fill LOAD backing"
    if covered then
      let file : Span := ⟨p .offset+va-p .address,size⟩
      need (file.within fileSize) "LOAD file backing ends outside the file"
      origins := origins.push file
  let #[origin] := origins | throw "ambiguous or missing LOAD backing"
  return origin

end Patchelf.Elf.ClassView
