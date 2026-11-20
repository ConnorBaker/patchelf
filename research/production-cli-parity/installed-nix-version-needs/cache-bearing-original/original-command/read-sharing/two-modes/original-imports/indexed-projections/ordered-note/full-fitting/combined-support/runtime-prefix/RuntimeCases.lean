import RuntimeWindow
import RuntimeRolePrefix
import Patchelf.Elf.FileTrailer
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
open SourceRuntime

private def body : ByteArray := ⟨#[65,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,
  1,0,1,0,0,0,0,0,16,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0]⟩
private def loads := [loadPages 4096 fun
  | .fileSize | .memorySize => 40
  | .flags => 4
  | _ => 0]
private def v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
private def r : PathNameRole := ⟨⟨0,0⟩,0,loads,#[(0x6ffffffe,16)],body.extract 0 4,#[],#[],#[]⟩
example : (window body (body.push 0) v loads 32 16).isSome = true := by decide
example : (window body (body.push 2) v loads 32 16).isSome = false := by decide

private def trailer : Except String (Bool × Bool × Bool × Bool) := do
  let before ← PathVersionNeeds.role body v r
  let zero ← PathVersionNeeds.role (body.push 0) v r
  let changed ← PathVersionNeeds.role (body.push 2) v r
  return ((window body (body.push 0) v loads 32 16).isSome,
    (window body (body.push 2) v loads 32 16).isSome,before == zero,before == changed)

private def installed (src : ByteArray) : Except String (Nat × Nat × Nat × Nat) := do
  let .ok pe := parse src | throw "source parse failed"
  let body := (FileTrailer.split src pe.elf).body
  let some source ← pathNameSource body | throw "missing original source roles"
  let mut roles := 0
  let mut entries := 0
  let mut records := 0
  let mut affine := 0
  for (_,rs) in source.worlds do
    for role in rs do
      roles := roles+1
      let es ← demandRows source.view body role.layers role.rows role.pool
      entries := entries+es.length
      for e in es do
        for z in e.reads do
          records := records+1
          let some _ := window body src source.view role.layers z.pos 16 | throw "record crosses trailer incompatibly"
          if let some off := pageOrigin role.layers ⟨z.pos,16⟩ then
            if off+16 ≤ body.size then affine := affine+1
      unless (← PathVersionNeeds.role src source.view role) == (← PathVersionNeeds.role body source.view role) do
        throw "runtime role demand differs"
  return (roles,entries,records,affine)

def main (args : List String) : IO Unit := do
  IO.println (repr (← IO.ofExcept trailer))
  for path in args do
    IO.println (repr (← IO.ofExcept (installed (← IO.FS.readBinFile path))))
