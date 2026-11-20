import TraceCommand
open FixedOrigin.Normal OriginalComparison.ForceCLI
local instance (t d f : String) : Decidable (Literal t d f) := by unfold Literal; infer_instance
def main (files : List String) : IO Unit := do
  let dest := "edited"
  let text := "/lib/" ++ String.ofList (List.replicate 200 'z')
  for (file,i) in files.zipIdx do
    let src ← IO.FS.readBinFile file
    let seen : Except String ByteArray := do
      if lit : Literal text dest file then
        let ⟨out,_⟩ ← Structural.fromOriginal src lit
        return out
      else throw "argument is reserved"
    match seen with
    | .error e => IO.println (repr (i,e))
    | .ok bytes =>
      let oracle ← IO.getEnv "GROWTH_NATIVE"
      let some path := oracle | throw (IO.userError "missing native oracle")
      let quiet ← IO.FS.readBinFile (System.FilePath.mk path / (toString i ++ "-0.elf"))
      let debug ← IO.FS.readBinFile (System.FilePath.mk path / (toString i ++ "-1.elf"))
      unless bytes == quiet && bytes == debug do throw (IO.userError "native publication differs")
      IO.println (repr (i,bytes.size,true))
