import SelectedPublic
open Patchelf.Elf.NeededReplacement Patchelf.Research.NeededPublic Patchelf.CLI
def VersionWord.Joint.writeSelected (input output : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile input
  let _ ← IO.ofExcept (qualifyPublication src)
  let raw ← IO.ofExcept (foreignReplaceWithSpelling src swap 4096)
  IO.FS.writeBinFile output (← IO.ofExcept (cachePublication src raw (alternate src)))
