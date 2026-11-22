import ValidPairLaw
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [file,position,source,dest] := args | throw (IO.userError "FILE POSITION MUTATED OUTPUT")
  let pos := position.toNat!
  let src := (← IO.FS.readBinFile file).set! pos 171
  IO.FS.writeBinFile source src
  let raw := "$ORIGIN/../lib".toUTF8
  let a : FlagArgs := {flags:=["--force-rpath"], values:=[("--set-rpath",.inr raw),("--output",.inl dest)], files:=#[source]}
  let o : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let pe ← ordinaryPathInput a src
  let some body := storedMode? src raw pe.elf true | throw (IO.userError "no stored proposal")
  let restored ← restorePathOutput a o src pe.elf (FileTrailer.split src pe.elf) body
  let ready := (pathOrNeededBytes a o src restored).map (fun _ => ())
  let run ← (flagFile a o ⟨source⟩).toBaseIO
  match run with
  | .error e => IO.println s!"restored changed {restored != body}, preparation {repr ready}, command refusal {e}"
  | .ok () =>
    let actual ← IO.FS.readBinFile dest
    IO.println s!"restored changed {restored != body}, preparation {repr ready}, chose restored {actual == restored}, final valid {(validateBytes actual).isOk}, saved original byte {actual[pos]? == src[pos]?}"
