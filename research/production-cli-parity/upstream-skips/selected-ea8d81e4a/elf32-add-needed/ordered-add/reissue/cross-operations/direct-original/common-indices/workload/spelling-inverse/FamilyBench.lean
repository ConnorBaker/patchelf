import Patchelf.CLI.Flags
open Patchelf.CLI

def ticks : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  let fields := ((stat.splitOn ") ").getLast!).splitOn " "
  return fields[11]!.toNat! + fields[12]!.toNat!

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "fixture directory")
  let home := System.FilePath.mk root
  let dst := home / "batch.out"
  let cases : List (String × String × String × Nat) := [
    ("witnessed.split","libfoo.so","witnessed.split.suffix-joint",10),
    ("many-32","libfoo.so","want.32",4),("many-128","libfoo.so","want.128",4),
    ("many-256","libfoo.so","want.256",4),("unique","bar.so","want.unique",4),
    ("no-common","libfoo.so","",4),("missing-input","libfoo.so","",4)]
  for (src,target,expected,count) in cases do
    IO.FS.writeBinFile dst "SENTINEL".toUTF8
    let bytes ← if expected == "" then pure "SENTINEL".toUTF8 else IO.FS.readBinFile (home / expected)
    let cpu ← ticks
    let start ← IO.monoNanosNow
    for _ in [:count] do
      let status ← runFlags ["--replace-needed","libbar.so",target,"--output",dst.toString,(home/src).toString]
      unless status == (if expected == "" then 1 else 0) do throw (IO.userError s!"wrong status on {src}")
    let elapsed := (← IO.monoNanosNow)-start
    let consumed := (← ticks)-cpu
    unless bytes == (← IO.FS.readBinFile dst) do throw (IO.userError s!"wrong destination on {src}")
    IO.println s!"{src} {count} {elapsed/1000} {consumed}"
