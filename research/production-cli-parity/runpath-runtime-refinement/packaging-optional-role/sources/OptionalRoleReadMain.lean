import Lean.Data.Json
import OptionalRoleBytes
open Lean ElfDenotation Growth LocalRoles RoleGeometry

private def bytes (v : ByteArray) := v.data.toList.map UInt8.toNat
private def raw (v : Option (Nat × Nat × ByteArray)) := toJson (v.map fun (addr,n,b) => (addr,n,bytes b))
private def content (v : Option (Nat × ByteArray)) := toJson (v.map fun (n,b) => (n,bytes b))

def main (args : List String) : IO Unit := do
  for arg in args do
    let file := Buffer.ofByteArray (← IO.FS.readBinFile arg)
    let observed := match contents file, rawRoles file with
      | .ok (m,p), .ok (x,y) => Json.mkObj [("main",raw x),("plt",raw y),("contents",toJson (content m,content p))]
      | .error e, _ | _, .error e => Json.mkObj [("error",toJson e)]
    IO.println observed.compress
