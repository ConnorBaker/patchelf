import RoleEffect
import GrowingCaller
import GrowingPathSource
open Patchelf.Elf ClassView FixedOrigin GrowingNames.Transport
def main (files : List String) : IO Unit := do
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
  for file in files do
    let src ← IO.FS.readBinFile file
    let test : Except String (Nat × Bool × Bool × Bool × String) := do
      let p ← Normal.core src text
      let ⟨tar,_⟩ ← GrowingNames.captureEncoded p.view
      let some a := p.start.s.linked[0]? | throw "missing original"
      let some b := tar.linked[0]? | throw "missing planned"
      let some cell := b.rows.find? (fun x => x.1 = 12) | throw "no init"
      let modified := {b with rows := b.rows.map (fun x => if x.1=12 then (x.1,x.2+4) else x)}
      let _ ← roleEffect text a b
      let result := (roleEffect text a modified).map fun _ => ()
      let .error error := result | throw "unexpected script admission"
      let refs ← pathRoleStrings b.pool b.rows
      let fresh ← pathRoleStrings modified.pool modified.rows
      return (cell.2,refs == fresh,retainPolicy b == retainPolicy modified,b.rows != modified.rows,error)
    IO.println (repr (file,test))
