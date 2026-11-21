import Patchelf.CLI.Flags
open Patchelf CLI
namespace DirectRemoval
def options (dest : String) (debug : Bool) : Options :=
  {outputPath := some ⟨dest⟩,debug := debug}

def writeOutput (dest : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let newFile := !(← dest.pathExists)
  IO.FS.writeBinFile dest bytes
  if newFile && !System.Platform.isWindows then
    let result ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
    if result.exitCode != 0 then throw <| IO.userError result.stderr

theorem ioLeft (x : α) (k : α → IO β) : (pure x >>= k : IO β)=k x := rfl

end DirectRemoval
