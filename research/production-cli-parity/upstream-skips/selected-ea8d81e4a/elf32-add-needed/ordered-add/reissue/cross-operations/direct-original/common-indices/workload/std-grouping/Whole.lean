import Patchelf.CLI.Flags
open Patchelf.CLI
def ticks : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  let cols := ((stat.splitOn ") ").getLast!).splitOn " "
  return cols[11]!.toNat! + cols[12]!.toNat!

def main (args : List String) : IO Unit := do
  let [src,out,loops] := args | throw (IO.userError "source dest repeat")
  let cpu ← ticks
  let start ← IO.monoNanosNow
  for _ in [:loops.toNat!] do
    let status ← runFlags ["--replace-needed","libbar.so","libfoo.so","--output",out,src]
    unless status == 0 do throw (IO.userError "flag command failed")
  IO.println s!"{loops} calls {((← IO.monoNanosNow)-start)/1000} us {((← ticks)-cpu)} ticks"
