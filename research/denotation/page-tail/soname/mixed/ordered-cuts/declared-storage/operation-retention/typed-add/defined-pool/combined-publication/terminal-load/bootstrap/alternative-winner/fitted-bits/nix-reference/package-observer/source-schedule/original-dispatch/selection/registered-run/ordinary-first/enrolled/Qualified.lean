import SelectedPackage
open Patchelf Elf CLI OriginalSelection
def qualified (argv : List String) : IO UInt32 := do
  let [src,dest,raw,flag] := argv | return 2
  let n := flag == "keep"
  let text := raw.toUTF8
  let opts : Options := {outputPath := some dest,consumers := [PackageSet.observe text]}
  match selected (← IO.FS.readBinFile src) text dest src opts n rfl rfl with
  | .ok _ => IO.println "original qualified"; return 0
  | .error e => IO.println e; return 1
#eval show IO Unit from do
  let code ← qualified ((← IO.getEnv "QUALIFIED").get!.splitOn "|")
  if code != 0 then throw (IO.userError s!"source qualifier returned {code}")
