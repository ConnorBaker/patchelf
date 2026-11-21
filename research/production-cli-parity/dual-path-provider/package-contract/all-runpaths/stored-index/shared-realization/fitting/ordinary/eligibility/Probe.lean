import FitSourceIngress
open Patchelf.Elf Patchelf.CLI ClassView PackageRpath.Fitting.Ingress

def main (args : List String) : IO Unit := do
  let file::request::mode::extra := args | throw (IO.userError "ELF REQUEST FORCE_OR_RUN [WHOLE RESTORED PREFIX]")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let text := request.toUTF8
  let force := mode == "force"
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let report := match acquire src text force with | .error err => err | .ok _ => "eligible"
  let fixed := (MappedPathSet.check src roles text force src).isOk
  let selection := (CanonicalFitting.select {forceRpath := force} src text pe.elf).isOk
  IO.println s!"{report}; owned={ (FileTrailer.ownership src pe.elf).stop }; size={src.size}; identity={fixed}; canonical={selection}"
  let stored := storedMode? src text pe.elf force
  IO.println s!"stored={stored.isSome}; identity_bytes={stored.any (· == src)}"
  if let [whole,restored,projected] := extra then
    let opts : Options := {forceRpath := force}
    let selected ← IO.ofExcept (CanonicalFitting.select opts src text pe.elf)
    let some raw := afterFit src text roles force (selected.val.image opts src text)
      | throw (IO.userError "first fitted checks refused")
    let parts := FileTrailer.split src pe.elf
    let flags : FlagArgs := {values := [("--set-rpath",.inr text)]}
    IO.FS.writeBinFile whole raw
    IO.FS.writeBinFile restored (← restorePathOutput flags opts src pe.elf parts raw)
    IO.FS.writeBinFile projected (← restorePathOutput flags opts src pe.elf parts (raw.extract 0 parts.body.size))
