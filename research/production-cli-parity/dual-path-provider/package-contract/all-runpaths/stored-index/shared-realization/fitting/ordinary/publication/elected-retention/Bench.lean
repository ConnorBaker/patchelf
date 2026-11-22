import Challenge
open Patchelf Elf ClassView MappedPathSet Chall
def bench (src dst : System.FilePath) (fast : Bool) : IO Unit := do
  let a ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile dst
  let some s ← IO.ofExcept (pathNameSource a) | throw (IO.userError "missing source")
  let some t ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing target")
  let start ← IO.monoMsNow
  IO.ofExcept (if fast then electedRetain a b s t else retainChanged a b)
  IO.println s!"{src} elected={fast} ms={(← IO.monoMsNow)-start}"
def timings : IO Unit := do
  for fast in [false,true,true,false] do
    bench "moved4096.so" "moved4096.so.cli" fast
    bench "tight-original" "tight-original.cli" fast
#eval timings
