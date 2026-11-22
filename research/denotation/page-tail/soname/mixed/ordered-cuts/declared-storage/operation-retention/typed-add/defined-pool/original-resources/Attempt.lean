import Source
open Patchelf Elf ClassView MappedPathSet CLI DefinedPool
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let e := (← IO.ofExcept ((parse b).mapError parseErrorMessage)).elf
    let pat := "$ORIGIN/../lib".toUTF8
    let opts : Options := {forceRpath:=true}
    let ver := (qualify b pat e).map fun q => (q.planned.count,q.original.names.size)
    let pre := moveOrdinaryPoolUsing b e pat (fun _ => .error "reached placement") true true
    let slow := separateOrdinaryPool opts b e pat true
    let .files a ← parseFlagArgs ["--force-rpath","--set-rpath","$ORIGIN/../lib","--output",file++".dest",file] {} false | throw (IO.userError "parse")
    let pub := slow >>= fun x => (pathOrNeededBytes a opts b x).map Prod.fst
    IO.println s!"{file} source={repr ver} probe={repr (pre.map (·.size))} separate={repr (slow.map (·.size))} continuation={repr (pub.map (·.size))}"
