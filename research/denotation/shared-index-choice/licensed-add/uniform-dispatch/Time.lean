import Patchelf.CLI.Flags

def main (argv : List String) : IO Unit := do
  let [src, dest, component, count] := argv | throw (IO.userError "expected source, destination, component, count")
  let mut statuses := #[]
  for _ in [:count.toNat!] do
    let t ← IO.monoNanosNow
    let status ← Patchelf.CLI.runFlags ["--add-rpath",component,"--output",dest,src]
    statuses := statuses.push (status,(← IO.monoNanosNow) - t)
  IO.println (repr statuses)
