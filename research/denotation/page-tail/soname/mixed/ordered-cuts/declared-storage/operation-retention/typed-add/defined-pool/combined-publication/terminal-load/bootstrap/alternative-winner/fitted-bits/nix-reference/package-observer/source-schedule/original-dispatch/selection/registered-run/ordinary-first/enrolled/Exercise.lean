import Meaning
import Apply
open Patchelf Elf ClassView CLI
def main (xs : List String) : IO UInt32 := do
  let [mode,action,file,dest,txt,addr] := xs | return 2
  let raw := txt.toUTF8
  let src ← IO.FS.readBinFile file
  let core := PackageSet.observe raw
  let extra := if addr.isEmpty then [] else [FileConsumer.retain "63-byte mapped package reading" (SourceWindow.reading addr.toNat! 255)]
  let roster := [core] ++ extra
  match action with
  | "inspect" => IO.println (repr (core.check src (← IO.FS.readBinFile dest))); return 0
  | "offer" =>
    let .files a ← parseFlagArgs ["--set-rpath",txt,"--output",dest,file] {} true | return 2
    let some out := admittedStored? a {outputPath := some dest,consumers := roster} src (fun _ _ _ _ => some none) | return 1
    IO.FS.writeBinFile dest out.val.1
    return 0
  | _ =>
    let args := (if action == "noclobber" then ["--no-clobber-old-sections"] else []) ++
      ["--set-rpath",txt,"--output",dest,file]
    runFlags args true (fun _ => if mode == "plain" then [] else roster)
      (fun _ => if mode == "both" then some (fun _ _ _ _ => some none) else none)
