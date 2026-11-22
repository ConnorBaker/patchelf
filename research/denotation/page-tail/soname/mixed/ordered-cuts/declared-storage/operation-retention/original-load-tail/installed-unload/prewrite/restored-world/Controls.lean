import RestoredWorld
import Patchelf.CLI.Flags
open Patchelf Elf Encoder ClassView LoadTail CLI ZeroForecast
private def status (x : Except String α) := match x with | .ok _ => "ok" | .error e => "refused "++e
def main (args : List String) : IO Unit := do
  let [path,request,store] := args | throw (IO.userError "source request outputs")
  let src ← IO.FS.readBinFile path
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let edited ← IO.ofExcept ((neededAddition e [request.toUTF8]).mapError CliError.message)
  let some names ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source role")
  let page := names.worlds.foldl (fun n s => max n s.1) 0
  let parts := FileTrailer.split src e
  let holes := parts.holes.filter (FileTrailer.hasData src)
  IO.println s!"original {src.size}, split {parts.body.size}, populated {holes.toList.map fun r => (r.start,r.stop)}"
  for (name,mask) in [("compact",none),("separate",some #[])] do
    let t := prepLayoutForEncodeWith (some page) (syncDtStrszInFile edited) mask (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true
    let some dbg := t.findIdxByName ".gnu_debuglink".toUTF8 | throw (IO.userError "missing debug link")
    let collision := {t with sections := t.sections.modify dbg (fun sec => {sec with offset:=⟨t.header.phoff.val+56⟩})}
    let collideEq := {collision with sections := collision.sections.modify dbg fun sec =>
      match sec.content with
      | .raw k h bs => {sec with content := .raw k h ((writeArray ProgramHeader.write t.phdrs).extract 56 (56+bs.size))}
      | _ => sec}
    for (variant,tree) in [("actual",t),("collision",collision),("equal",collideEq)] do
      let b := encodeBody tree
      let outcome := FileTrailer.restore src e parts b
      let .ok out := outcome | IO.println s!"{name} {variant}: restore={status outcome}"; continue
      if variant=="actual" then
        let expected ← IO.ofExcept (if name=="compact" then
          FileTrailer.restore src e parts (encodeEditWith none e edited) else placedStringPool {} src e edited names (some 0))
        unless out==expected do throw (IO.userError "different from actual placement")
      IO.FS.writeBinFile (store++"-"++name++"-"++variant++".raw") b
      IO.FS.writeBinFile (store++"-"++name++"-"++variant++".out") out
      for (label,m) in [("main",ProgramTableUse.linuxMain),("opened",.glibcOpened)] do
        let law := qualifiesWorld src e tree m
        let before := plannedWorld tree m
        let after := world out m 4096
        let ph := writeArray ProgramHeader.write tree.phdrs
        let phys := out.extract tree.header.phoff.val (tree.header.phoff.val+ph.size)
        let agrees := match before,after with
          | .ok (v,ls,o),.ok (u,ts,p) => v==u && o==p && (ls.map (fun (p : LoadPages) => (p.fileVA,p.fileBase,p.zeroVA,p.readable,p.hasFile)) == ts.map (fun (p : LoadPages) => (p.fileVA,p.fileBase,p.zeroVA,p.readable,p.hasFile)))
          | _,_ => false
        IO.println s!"{name} {variant} {label}: law={status law}, planned={status before}, fresh={status after}, identicalWorld={agrees}, pht={ph==phys}, raw={b.size}, restored={out.size}, equal={b==out}"
