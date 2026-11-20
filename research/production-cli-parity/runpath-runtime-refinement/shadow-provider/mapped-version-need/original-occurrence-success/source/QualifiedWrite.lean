import QualifiedSwap
open Patchelf.Elf.StoredNeeded
def VersionWord.Joint.writeQualified (input output : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile input
  let r ← IO.ofExcept (VersionWord.Joint.qualifySwap src)
  IO.FS.writeBinFile output (emit src r.words)
