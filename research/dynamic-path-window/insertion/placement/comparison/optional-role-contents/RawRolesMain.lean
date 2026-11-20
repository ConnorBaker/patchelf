import OptionalRoleBytes
open ElfDenotation Growth TypedRelocations
private def extent (v : Nat × Nat × ByteArray) := (v.1,v.2.1,v.2.2.size)
def main (args : List String) : IO Unit := do
  let row : Row .rela := ⟨1,0,0,(0 : Int64)⟩
  let le := Table.encode .little .rela [row]
  let be := Table.encode .big .rela [row]
  IO.println (repr ("one row, different byte orders",le == be,le.size,be.size))
  let ref :: _ := args | throw (IO.userError "expected reference file")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile ref)
  let original ← IO.ofExcept (RoleGeometry.contents src)
  let geometry ← IO.ofExcept (RelocationNames.geometry src)
  for name in args do
    let file := Buffer.ofByteArray (← IO.FS.readBinFile name)
    let values := (RoleGeometry.rawRoles file).map fun (m,p) =>
      (m.map extent,p.map extent)
    let bytes := (RoleGeometry.contents file).map (· == original)
    let coords := (RelocationNames.geometry file).map fun other => decide (other = geometry)
    IO.println (repr (name,values,bytes,coords))
