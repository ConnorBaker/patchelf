import StoredPair
open Patchelf.CLI Patchelf.CLI.ForeignPair Patchelf.Elf.StoredNeeded
def main (argv : List String) : IO Unit := do
  let [file,dest,mode] := argv | throw (IO.userError "expected source and destination")
  let src ← IO.FS.readBinFile file
  let path := "$ORIGIN/providers"
  let name := "libnix-probe.so"
  let force := mode == "force"
  let s ← IO.ofExcept (qualify src path.toUTF8 name.toUTF8 force)
  unless s.middle.before.all (fun r => !(r.any (fun x => x.1 == 15 || x.1 == 29 || (x.1 == 1 && x.2 == name.toUTF8)))) do
    throw (IO.userError "expected fresh path and dependency")
  let rc ← runFlags ((if force then ["--force-rpath"] else []) ++ ["--set-rpath",path,"--add-needed",name,"--output",dest,file])
  unless rc == 0 do throw (IO.userError "flag command failed")
  let result ← IO.FS.readBinFile dest
  unless result == emit src s.last do throw (IO.userError "published bytes differ from source plan")
  IO.println s!"{s.middle.before.length} source roles, {s.first.length} and {s.last.length} assignments, {result.size} bytes"
