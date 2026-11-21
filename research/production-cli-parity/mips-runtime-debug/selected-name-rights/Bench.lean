import Patchelf.CLI.Flags
def main (args : List String) : IO Unit := do
  for _ in [:11] do
    let start ← IO.monoNanosNow
    let status ← Patchelf.CLI.runFlags args true
    if status != 0 then throw (IO.userError s!"command returned {status}")
    IO.println ((← IO.monoNanosNow) - start)
