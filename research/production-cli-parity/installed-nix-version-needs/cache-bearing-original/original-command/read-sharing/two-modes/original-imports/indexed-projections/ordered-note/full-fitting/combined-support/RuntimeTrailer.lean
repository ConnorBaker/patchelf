import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView

private def body : ByteArray := ⟨#[
  65,0,66,0, 0,0,0,0, 0,0,0,0, 0,0,0,0,
  1,0,1,0, 0,0,0,0, 16,0,0,0, 0,0,0,0,
  1,0,0,0, 0,0,2,0]⟩

private def loads := [loadPages 4096 fun
  | .fileSize | .memorySize => 40
  | .flags => 4
  | _ => 0]

private def observed (bytes : ByteArray) := do
  let v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
  let role : PathNameRole := ⟨⟨0,0⟩,0,loads,#[(0x6ffffffe,16)],bytes.extract 0 4,#[],#[],#[]⟩
  PathVersionNeeds.role bytes v role

def main : IO Unit := do
  let a := "A".toUTF8
  let b := "B".toUTF8
  for (bytes, name, offset) in [(body,a,none),(body.push 0,a,some 40),(body.push 2,b,some 40)] do
    let origin ← IO.ofExcept (initialOffset loads bytes.size 40)
    let demands ← IO.ofExcept (observed bytes)
    unless origin == offset && demands == [(a,1,[(1,0,2,name)])] do
      throw (IO.userError s!"unexpected origin or version demand for {bytes.size} bytes")
    IO.println s!"{bytes.size} bytes, origin {repr origin}, version name {String.fromUTF8! name}"
