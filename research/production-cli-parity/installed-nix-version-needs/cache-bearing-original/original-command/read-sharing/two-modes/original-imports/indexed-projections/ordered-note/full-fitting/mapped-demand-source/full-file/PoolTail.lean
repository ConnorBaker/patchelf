import ElectedPoolPrefix
import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView

private def body : ByteArray := ⟨#[
  0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  1,0,1,0,0,0,0,0, 16,0,0,0,0,0,0,0,
  1,0,0,0,0,0,2,0, 0,0,0,0,0,0,0,0,
  65]⟩
private def loads := [loadPages 4096 fun
  | .fileSize | .memorySize => 51
  | .flags => 4
  | _ => 0]
private def read (bytes : ByteArray) := do
  let v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
  let rows := #[(5,48),(10,3),(0x6ffffffe,16)]
  let (_,pool) ← v.mappedPool bytes loads rows
  let r : PathNameRole := ⟨⟨0,0⟩,0,loads,rows,pool,#[],#[],#[]⟩
  let ds ← PathVersionNeeds.role bytes v r
  return (pool,ds)

def main : IO Unit := do
  for (bytes,name) in [(body,"A"),((body.push 0).push 0,"A"),((body.push 66).push 0,"AB")] do
    let (pool,ds) ← IO.ofExcept (read bytes)
    unless ds == [(name.toUTF8,1,[(1,0,2,name.toUTF8)])] do throw (IO.userError "unexpected demand")
    IO.println s!"{bytes.size} bytes, pool {repr pool.data}, provider and auxiliary {name}"
