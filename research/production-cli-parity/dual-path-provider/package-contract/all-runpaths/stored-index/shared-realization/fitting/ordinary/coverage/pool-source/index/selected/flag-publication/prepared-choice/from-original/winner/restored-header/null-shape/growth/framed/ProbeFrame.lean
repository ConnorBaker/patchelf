import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  let [file, req, dest] := args | throw (IO.userError "expected input, new path and output directory")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let v ← IO.ofExcept ((Adapter.ofElfFile pe.elf).mapError reprStr)
  let #[row] := (pe.elf.dynamic.getD #[]).filter (·.isRpathish) | throw (IO.userError "singleton path")
  let text := req.toUTF8
  let n := (FileTrailer.split src pe.elf).body.size
  for force in [false,true] do
    let some (_,some slot) := exclusiveSlotAt? src pe.elf v row none (some text) | throw (IO.userError "no versioned fitting slot")
    let val ← IO.ofExcept ((slot.convert (if force then 15 else 29)).mapError reprStr)
    let body := val.extract 0 n
    let selected := framedPathFile? src body n pe.elf text force
    let wrong := framedPathFile? src (body.set! 7 255) n pe.elf text force
    if let some written := selected then IO.FS.writeBinFile (System.FilePath.mk dest / s!"out-{force}") written
    let parts := FileTrailer.split src pe.elf
    let restored ← IO.ofExcept (FileTrailer.restore src pe.elf parts body)
    let output := System.FilePath.mk dest / s!"public-{force}"
    let flags := if force then ["--force-rpath"] else []
    let a : FlagArgs := {flags, values:=[("--set-rpath",.inr text),("--output",.inl output.toString)],files:=#[file]}
    let opts : Options := {forceRpath:=force,outputPath:=some output}
    let ret ← restorePathOutput a opts src pe.elf parts body
    let (_,edit) ← (flagRunActions a opts true).run ⟨ProgramEditSource.ofInput parts.body pe,none,none⟩
    let preferred ← preferredPathOutput a opts src
    flagFile a opts ⟨file⟩
    let published ← IO.FS.readBinFile output
    IO.println s!"stored={(storedMode? src text pe.elf force).isSome} ordinaryBody={edit.bytes==body} preferred={preferred==val} published={published==val}"
    IO.println s!"restore={restored.size} reachesFrame={decide (restored.size>body.size+(src.size-parts.body.size))} sameReturn={ret==val}"
    IO.println s!"force={force} n={n} source={src.size} selected={selected.isSome} changed={val != src} bodyValid={(validateBytes body).isOk} valid={selected.any fun x => (validateBytes x).isOk} tail={repr (val.extract n val.size).data} wrong={wrong.isSome} wrongValid={(validateBytes (body.set! 7 255)).isOk}"
