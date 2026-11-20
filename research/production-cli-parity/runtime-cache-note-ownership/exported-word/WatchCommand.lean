import Patchelf.CLI.Flags
def main (args : List String) : IO Unit := do
  let path :: inputs := args | throw (IO.userError "path expected")
  for f in inputs do
    for (name,flags) in [("same",["--force-rpath","--set-rpath",path]),("changed",["--set-rpath",path ++ ":" ++ path])] do
      let rc ← Patchelf.CLI.runFlags (flags ++ ["--output",f ++ "." ++ name ++ ".acf1",f])
      IO.println s!"{f} {name} {rc}"
