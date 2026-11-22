import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI MappedPathSet
def main (args : List String) : IO Unit := do
  let [file, destination, requested] := args | throw (IO.userError "SOURCE PREFIX")
  let src ← IO.FS.readBinFile file
  let raw := requested.toUTF8
  let .files a ← parseFlagArgs ["--force-rpath","--set-rpath",requested,"--output",destination,file] {}
    | throw (IO.userError "flags")
  let opts : Options := {forceRpath := true,outputPath := some ⟨destination⟩}
  let pe ← ordinaryPathInput a src
  let some body := storedMode? src raw pe.elf true | throw (IO.userError "no stored winner")
  let e ← IO.ofExcept ((parse body).mapError reprStr)
  let parts := FileTrailer.split src pe.elf
  let own := FileTrailer.ownership body e.elf
  let rs := parts.holes.filter (FileTrailer.hasData src)
  for r in rs do
    let free := !own.ranges.any (fun a => r.start < a.stop && a.start < r.stop)
    IO.println s!"hole {r.start} {r.stop}, free {free}, same {src.extract r.start r.stop==body.extract r.start r.stop}, empty {!(FileTrailer.hasData body r)}"
  let restored ← IO.ofExcept (FileTrailer.restore src pe.elf parts body)
  let preferred ← preferredPathOutput a opts src
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source")
  let policy (b : ByteArray) : IO Bool := do
    let some t ← IO.ofExcept (pathNameSource b) | throw (IO.userError "no target")
    return policies s == policies t
  IO.println s!"source {src.size}, split {parts.body.size}, stored {body.size}, restore {restored.size}, preferred {preferred.size}, populated {rs.size}, body=restore {body==restored}, restore=preferred {restored==preferred}"
  IO.println s!"policies on stored {← policy body}, restored {← policy restored}, preferred {← policy preferred}"
  IO.FS.writeBinFile (destination++".preferred") preferred
  IO.FS.writeBinFile (destination++".body") body
