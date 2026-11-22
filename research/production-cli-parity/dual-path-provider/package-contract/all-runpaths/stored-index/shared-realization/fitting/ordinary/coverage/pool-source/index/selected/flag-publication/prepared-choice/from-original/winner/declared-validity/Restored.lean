import ValidPairLaw
open Patchelf Elf CLI

def inspect (label : String) (src raw : ByteArray) : IO Unit := do
  let a : FlagArgs := {flags:=["--force-rpath"], values:=[("--set-rpath",.inr raw)]}
  let o : Options := {forceRpath:=true}
  let pe ← ordinaryPathInput a src
  let parts := FileTrailer.split src pe.elf
  let occupied := parts.holes.filter (FileTrailer.hasData src)
  let active := (validateBytes src).isOk
  let some body := storedMode? src raw pe.elf true |
    IO.println s!"{label} source-valid {active} populated {occupied.size} no stored candidate"
    return
  let out ← restorePathOutput a o src pe.elf parts body
  IO.println s!"{label} source-valid {active} populated {occupied.size} stored-changed {body != src} stored-valid {(validateBytes body).isOk} restored-changed {out != body} restored-valid {(validateBytes out).isOk}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "SOURCE")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let holes := (FileTrailer.split src pe.elf).holes
  let raw := "$ORIGIN/../lib".toUTF8
  inspect "original" src raw
  let some r := holes[0]? | return
  inspect s!"first-hole@{r.start}" (src.set! r.start 171) raw
  let some r := holes.back? | return
  inspect s!"last-hole@{r.stop-1}" (src.set! (r.stop-1) 193) raw
