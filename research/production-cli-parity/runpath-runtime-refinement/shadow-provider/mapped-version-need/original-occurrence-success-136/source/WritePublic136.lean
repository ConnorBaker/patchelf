import Public136
open Patchelf.Elf.NeededReplacement Patchelf.Research.NeededPublic
def VersionWord.Joint.writePublic136 (input output : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile input
  let _ ← IO.ofExcept (qualify src)
  IO.FS.writeBinFile output (← IO.ofExcept (foreignReplaceWithSpelling src swap 4096))
