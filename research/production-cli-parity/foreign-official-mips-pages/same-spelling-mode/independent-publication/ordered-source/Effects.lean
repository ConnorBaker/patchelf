import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf ClassView

def observe (src dst : ByteArray) (forces : Bool) : Except String String := do
  let v ← view src
  let text := "/nonexistent".toUTF8
  let tag := if forces then 15 else 29
  let old ← v.dynamicStrings src
  let roles ← v.mipsRoles src false
  let writer ← setClassPath src text forces none 4096 false
  let strict := mipsModePublication src dst text tag
  let first := roles.head?.bind (fun p => p.2.head?)
  let names := fun (rs : Array (Nat × ByteArray)) => rs.map fun (k,n) => (k,String.fromUTF8? n)
  return s!"{names old} / {first.map (fun p => names p.2)}, pure={(writer==dst)}, published={strict.isOk}"

def main (args : List String) : IO Unit := do
  let [a,b,t] := args | throw (IO.userError "source, target and requested tag required")
  IO.println (← IO.ofExcept (observe (← IO.FS.readBinFile a) (← IO.FS.readBinFile b) (t=="15")))
