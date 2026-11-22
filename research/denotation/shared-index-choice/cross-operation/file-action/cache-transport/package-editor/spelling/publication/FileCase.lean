import SpellingFileSource
open Patchelf Elf CLI ClassView StoredNeeded
def main (argv : List String) : IO Unit := do
  let [mode,src,dst] := argv | throw (IO.userError "MODE INPUT OUTPUT")
  let both := ("libboth.so","libboth.so:x")
  let other := ("libother.so","libother.so:x")
  let (pairs,expected) ← match mode with
    | "both" => pure ([both,other],[other,both])
    | "one" => pure ([other],[other])
    | "repeated" => pure ([(other.1,"discarded.so"),other],[other])
    | _ => throw (IO.userError "unknown case")
  let literal := pairs.flatMap (fun (x,y) => ["--replace-needed",x,y]) ++ ["--output",dst,src]
  let .files a ← parseFlagArgs literal {} | throw (IO.userError "expected a file action")
  unless a.replacements == expected.map (fun (x,y) => (x.toUTF8,y.toUTF8)) do
    throw (IO.userError "unexpected replacement normalization")
  let ids := [(25,47),(25,50)]
  let file ← IO.FS.readBinFile src
  let out ← IO.ofExcept <| PrivateSpellingPublication.fromOriginal file a.replacements ids dst
  let status ← CLI.runFlags literal (objects := ids)
  unless status == 0 && (← IO.FS.readBinFile dst) == out.out && (← IO.FS.readBinFile src) == file do
    throw (IO.userError "registered publication differs from certificate")
  IO.println s!"certified {file.size} -> {out.out.size}"
