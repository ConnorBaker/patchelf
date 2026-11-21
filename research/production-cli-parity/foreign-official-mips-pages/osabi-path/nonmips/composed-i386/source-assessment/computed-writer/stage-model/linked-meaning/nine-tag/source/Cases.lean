import NormalNames
import FinishNames
open Patchelf Elf CLI ClassView PoolAppend I386Image
private def check (src raw : ByteArray) (force : Bool) := do
  let abi := OsAbi.ofByte 3
  let cap ← GroupNames.normal src raw abi force
  let v ← view src
  let staged ← setClassOsAbi v src abi.encode
  let o ← original staged raw
  let q ← o.prepare (if force then 15 else 29) 4096
  let sample ← q.observe o
  let _ ← q.finish o sample
  let actual ← setClassPath staged raw force none 4096 false
  need (actual==cap.val) "actual setter disagrees with source-determined bytes"
  let target ← view actual
  let four ← target.stringRoles actual stringRefTag
  let nine ← target.stringRoles actual pathStringTag
  return (actual,actual.size,four.map (fun (r : Array (Nat × ByteArray)) => r.map Prod.fst),nine.map (fun (r : Array (Nat × ByteArray)) => r.map Prod.fst))
private def header (src : ByteArray) (enrolled : Nat → Bool) := do
  let v ← view src
  let staged ← setClassOsAbi v src 3
  let before ← v.stringRoles src enrolled
  let after ← (← view staged).stringRoles staged enrolled
  return before == after

private def four (src raw : ByteArray) (force : Bool) := do
  let v ← view src
  let staged ← setClassOsAbi v src 3
  let o ← original staged raw
  let q ← o.prepare (if force then 15 else 29) 4096
  let s ← q.observe o
  let _ ← q.finish o s
  return ()

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    IO.println s!"header {file} four={repr (header src stringRefTag)} nine={repr (header src pathStringTag)}"
    for mode in [false,true] do
      IO.println s!"four {file} {mode} {repr (four src "$ORIGIN/libs".toUTF8 mode)}"
      let result := check src "$ORIGIN/libs".toUTF8 mode
      IO.println s!"nine {file} {mode} {repr (result.map Prod.snd)}"
      if let .ok (out, _) := result then
        unless out == (← IO.FS.readBinFile s!"{file}.{mode}.file") do
          throw (IO.userError "public command output differs from planned bytes")
