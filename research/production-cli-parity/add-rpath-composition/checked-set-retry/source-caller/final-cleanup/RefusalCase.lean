import Cleaned
open Patchelf Elf ClassView CLI MappedPathSet AddPublication

def checkOverlap (file : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let dest := file++".final"
  let opt : Options := {outputPath:=some dest}
  let c ← IO.ofExcept (cleanedOriginal src "x".toUTF8 file dest)
  let sum := fun (b : ByteArray) => match validateBytes b with | .ok _ => "ok" | .error e => e.message
  let tested := checkedCandidate src c.roles c.raw false c.bytes
  IO.FS.writeBinFile dest "sentinel".toUTF8
  let real ← (flagFile (addArgs "x".toUTF8 dest file) opt ⟨file⟩).toBaseIO
  IO.println s!"qualified src={sum src} cleaned={sum c.bytes} checked={tested.isOk} store={(storedMode? src c.raw c.parsed.elf false).isSome} actual={match real with | .ok _ => "ok" | .error e => toString e} untouched={(← IO.FS.readBinFile dest)=="sentinel".toUTF8}"
