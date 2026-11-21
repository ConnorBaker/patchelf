import Patchelf.CLI.Flags
def main (args : List String) : IO Unit := do
  for line in (← IO.FS.readFile args.head!).splitOn "\n" do
    unless line.isEmpty do
      let label :: argv := line.splitOn "\t" | throw <| IO.userError "missing label"
      IO.println ("CASE " ++ label)
      IO.eprintln ("CASE " ++ label)
      let status ← Patchelf.CLI.runFlags argv
      IO.println s!"STATUS {status}"
