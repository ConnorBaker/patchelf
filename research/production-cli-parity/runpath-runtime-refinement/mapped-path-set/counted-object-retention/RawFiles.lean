import Patchelf.CLI.PathSet
open Patchelf Patchelf.Elf ClassView

def loop : List String → IO Unit
| file::operand::mode::outFile::rest => do
  let src ← IO.FS.readBinFile file
  let raw ← IO.FS.readBinFile operand
  let source ← IO.ofExcept (pathNameSource src)
  let force := mode == "force"
  let out := MappedPathSet.chooseRawSet src source raw force (Patchelf.CLI.PathSet.ordinary src raw force 4096 false)
  match out with
  | .error e => IO.println s!"REFUSE {file} {operand} {mode}: {e}"
  | .ok bytes =>
    IO.FS.writeBinFile outFile bytes
    let repeated := MappedPathSet.chooseRawSet bytes (← IO.ofExcept (pathNameSource bytes)) raw force
      (Patchelf.CLI.PathSet.ordinary bytes raw force 4096 false)
    IO.println s!"OK {file} {operand} {mode}: repeat={repeated.toOption.any (·==bytes)}"
  loop rest
| [] => pure ()
| _ => throw (IO.userError "expected source operand mode output groups")
def main := loop
