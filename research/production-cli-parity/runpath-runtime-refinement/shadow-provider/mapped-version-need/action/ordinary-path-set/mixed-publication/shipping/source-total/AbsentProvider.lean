import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf NeededReplacement

#eval show IO Unit from do
  let some file ← IO.getEnv "PROBE" | throw <| IO.userError "supply the original file in PROBE"
  for _ in [:3] do
    let src ← IO.FS.readBinFile file
    let start ← IO.monoMsNow
    let r := mixedPathSpelling src "$ORIGIN/a".toUTF8 [("libchoice.so".toUTF8,"not-mapped.so".toUTF8)]
    IO.println (repr (r.map ByteArray.size))
    IO.println ((← IO.monoMsNow)-start)
