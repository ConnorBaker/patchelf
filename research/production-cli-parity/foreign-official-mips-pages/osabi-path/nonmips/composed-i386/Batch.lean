import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  for row in (← IO.FS.readFile args[0]!).splitOn "\n" do
    if !row.isEmpty then
      let key :: argv := row.splitOn "\t" | throw (IO.userError "missing case")
      IO.println s!"CASE {key}"
      IO.eprintln s!"CASE {key}"
      IO.println s!"STATUS {← runFlags argv}"
