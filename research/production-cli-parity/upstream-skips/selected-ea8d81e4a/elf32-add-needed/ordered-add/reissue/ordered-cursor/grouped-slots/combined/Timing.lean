import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let dir := args.head!
  for (label,file,request) in [
    ("full balanced", "add-needed-anchor.2", ["--remove-needed","libfoo.so","--add-needed","libfoo.so"]),
    ("stripped balanced", "add-needed-anchor-stripped.2", ["--remove-needed","libfoo.so","--add-needed","libfoo.so"]),
    ("remove and rename", "add-needed-anchor.2", ["--remove-needed","libfoo.so","--replace-needed","libbar.so","libfoo.so"]),
    ("identity rename", "add-needed-anchor.2", ["--replace-needed","absent.so","libfoo.so"]),
    ("missing spelling", "add-needed-anchor.2", ["--remove-needed","libfoo.so","--add-needed","not-in-the-pool.so"]),
    ("different count", "different", ["--remove-needed","libbar.so","--add-needed","libbar.so"]),
    ("cached identity", "marked-cache", ["--remove-needed","libbar.so","--add-needed","libbar.so"])] do
    for _ in [:3] do
      let a ← IO.monoNanosNow
      let rc ← runFlags (request++["--output",dir++"/time-output",dir++"/"++file])
      let b ← IO.monoNanosNow
      IO.println (label++"|"++toString rc++"|"++toString (b-a))
