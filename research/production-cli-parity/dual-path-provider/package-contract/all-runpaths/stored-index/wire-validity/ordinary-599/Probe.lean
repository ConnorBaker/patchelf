import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def main (args : List String) : IO Unit := do
  let [input,output,mode] := args | throw (IO.userError "input output force/run")
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let raw := "RIGIN".toUTF8
  let force := mode=="force"
  let a : FlagArgs := {flags:=if force then ["--force-rpath"] else [], values:=[("--set-rpath",.inr raw),("--output",.inl output)],files:=#[input]}
  let opts : Options := {forceRpath:=force,outputPath:=some ⟨output⟩}
  let label (f : ByteArray) := (StoredRunpath.read f).map fun (r,_) => (r.head.dyn.link,r.sym.link)
  let alternate (f : ByteArray) := (label f).map fun (d,s) => (validateBytesAtPools f d s).isOk
  let declared (f : ByteArray) := do
    let v ← view f
    let d ← v.section f ".dynamic"
    let y ← v.section f ".dynsym"
    return (d.link,y.link,(validateBytesAtPools f d.link y.link).isOk)
  let chosen := (view src >>= fun v => StoredRunpath.setWithCapacity v src raw)
  IO.println s!"movable={(movablePath? a opts src).isSome} actualOutput={out.size} default={repr (validateBytes src)}/{repr (validateBytes out)}"
  IO.println s!"sectionLinks={repr (declared src)}/{repr (declared out)}"
  IO.println s!"elected={repr (label src)}/{repr (label out)} alt={repr (alternate src)}/{repr (alternate out)} storedSelf={storedPathNative out} licensed={storedPathValid src out raw} recomputes={chosen.toOption==some out}"
