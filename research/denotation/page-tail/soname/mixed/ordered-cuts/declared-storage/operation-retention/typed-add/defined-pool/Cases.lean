import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (argv : List String) : IO Unit := do
  let [file,base] := argv | return
  let raw := "$ORIGIN/../lib".toUTF8
  let .files a ← parseFlagArgs ["--force-rpath","--set-rpath","$ORIGIN/../lib","--output",base++".out",file] {} false | return
  let opts : Options := { forceRpath := true }
  let src ← IO.FS.readBinFile file
  let parsed ← ordinaryPathInput a src
  let e := parsed.elf
  let demands ← IO.ofExcept (InitialLoadTail.fromImage src)
  let report := fun (name : String) (res : Except String ByteArray) => do
    match res with
    | .error err => IO.println s!"{name} producer={err}"
    | .ok b =>
      IO.FS.writeBinFile (base++"."++name) b
      let keep := do InitialLoadTail.retain demands (← view b) b
      let check := (pathOrNeededBytes a opts src b).map Prod.fst
      IO.println s!"{name} size={b.size} object={repr (MappedPathSet.retainChanged src b)} retain={repr keep} published={repr (check.map (·.size))}"
      if let .ok out := check then IO.FS.writeBinFile (base++"."++name++".out") out
  let attempt := fun (n : String) (act : IO ByteArray) => do
    match ← act.toBaseIO with
    | .ok b => report n (.ok b)
    | .error err => IO.println s!"{n} producer={err}"
  attempt "preferred" (preferredPathOutput a opts src)
  attempt "ordinary" (ordinaryPathBody a opts src false parsed)
  report "basic" (moveOrdinaryPool src e raw false)
  report "adaptive" (moveOrdinaryPool src e raw true)
  report "separate" (separateOrdinaryPool opts src e raw true)
  for n in ["selected","upstream"] do
    report n (.ok (← IO.FS.readBinFile (base++"-"++n)))
