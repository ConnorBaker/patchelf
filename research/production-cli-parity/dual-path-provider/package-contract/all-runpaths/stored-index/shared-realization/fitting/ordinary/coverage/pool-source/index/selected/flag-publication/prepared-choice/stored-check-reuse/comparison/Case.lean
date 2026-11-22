import Alternatives
import Compact
import OnlyElected
open Patchelf Elf ClassView MappedPathSet CLI

def main (args : List String) : IO Unit := do
  let [file, mode, stage, expected] := args | throw (IO.userError "file mode stage expected")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let raw := match mode with
    | "identity" => "$ORIGIN/".toUTF8
    | "counted" => "$ORIGIN/../lib".toUTF8.push 0
    | "empty" => ByteArray.empty
    | _ => "$ORIGIN/../lib".toUTF8
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let start ← IO.monoMsNow
  let result := match stage with
    | "old" => storedMode? src raw pe.elf true
    | "compact" => StoredCompact.storedMode src raw pe.elf true
    | "elected" => OnlyElected.storedMode src raw pe.elf true
    | "identity" => Compare.identityOnly src raw pe.elf true
    | "singleton" => Compare.singletonOnly src raw pe.elf true
    | _ => StoredReuse.storedMode' src raw pe.elf true
  let size := result.map (·.size)
  IO.println s!"{mode} {stage} ms {((← IO.monoMsNow)-start)} output {size} multiple {PathOccurrences.multiple s} whole-body {(FileTrailer.split src pe.elf).body == src}"
  if expected == "none" then
    unless result.isNone do throw (IO.userError "expected refusal")
  else
    let bytes ← IO.FS.readBinFile expected
    unless result == some bytes do throw (IO.userError "different result bytes")
