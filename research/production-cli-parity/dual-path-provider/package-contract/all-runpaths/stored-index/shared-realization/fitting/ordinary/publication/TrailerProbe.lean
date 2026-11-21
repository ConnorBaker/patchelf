import OrdinaryPublication
open Patchelf.Elf Patchelf.CLI
def main (argv : List String) : IO Unit := do
  let [source,target] := argv | throw <| IO.userError "expected original and candidate"
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let parts := FileTrailer.split src parsed.elf
  let nonzero := parts.holes.filter (FileTrailer.hasData src)
  let restored ← IO.ofExcept (FileTrailer.restore src parsed.elf parts out)
  let a := PackageRpath.Publication.forceArgs "$ORIGIN/../lib".toUTF8 target #[source]
  let opts : Options := {forceRpath := true, outputPath := some ⟨target⟩}
  let ret ← restorePathOutput a opts src parsed.elf parts out
  IO.println s!"{parts.body == src} {parts.holes.size} {nonzero.size} {restored == out} {ret == out} {(commandSectionNames parsed.elf).isOk} {parsed.elf.header.objType}"
  for h in parts.holes do IO.println s!"{h.start} {h.stop}"
