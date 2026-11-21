import Patchelf.CLI.Flags
def main (args : List String) : IO Unit := do
  let root :: out :: names := args | throw (IO.userError "ROOT DEST FILES")
  for name in names do
    for (label,need) in [("changed","libfoo.so"),("absent","absent-name.so")] do
      let dest := s!"{out}/{name}-{label}"
      let rc ← Patchelf.CLI.runFlags ["--remove-needed",need,"--output",dest,s!"{root}/{name}.so"] true
      IO.println s!"{name} {label} {rc}"
