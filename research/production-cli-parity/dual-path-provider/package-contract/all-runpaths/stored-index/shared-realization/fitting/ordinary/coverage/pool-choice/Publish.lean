import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI ClassView
def main (args : List String) : IO Unit := do
  let [srcPath,path,dest] := args | throw (IO.userError "source candidate dest")
  let src ← IO.FS.readBinFile srcPath
  let candidate ← IO.FS.readBinFile path
  let w := "$ORIGIN/../lib".toUTF8
  let opts : Options := {forceRpath := true, outputPath := some ⟨dest⟩}
  let a : FlagArgs := {flags := ["--force-rpath"],values := [("--set-rpath",.inr w),("--output",.inl dest)],files := #[srcPath]}
  let validate (b : ByteArray) := match validateBytes b with
    | .error e => throw (IO.userError e.message)
    | .ok _ => pure ()
  validate candidate
  publishPathOrNeeded a opts ⟨srcPath⟩ src candidate
  let actual ← IO.FS.readBinFile dest
  validate actual
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  let _ ← IO.ofExcept (MappedPathSet.check src roles w true actual)
  IO.println s!"publication validation and fresh semantic check passed; exact={actual==candidate}"
