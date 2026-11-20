import Patchelf.CLI.Flags
open Patchelf.Elf StoredNeeded NeededReplacement
private def status {α : Type} : Except String α → String
  | .ok _ => "ok"
  | .error e => "error " ++ e
def main (args : List String) : IO Unit := do
  for stem in args do
    let file ← IO.FS.readBinFile stem
    let probe := fun (pairs : List Names) => status (foreignReplaceWithSpelling file pairs 4096)
    IO.println (repr (stem,status ((noRuntimeCache file.size).run file),status (MappedRequirements.elect file),
      ([[],[("libchoice.so","other.so")],[("libchoice.so","libchoice.so")],[("not-present","other.so")],[("libchoice.so","")]] :
        List (List (String × String))).map fun ps => probe (ps.map fun (a,b) => (a.toUTF8,b.toUTF8))))
  for left in args do
    for right in args do
      let a ← IO.FS.readBinFile left
      let b ← IO.FS.readBinFile right
      let path : System.FilePath := "controlled-publication"
      let sentinel := "existing destination".toUTF8
      IO.FS.writeBinFile path sentinel
      let result ← try
        Patchelf.CLI.publishPathOrNeeded {values := [("--output", .inl path.toString)]} {outputPath := some path} left a b
        pure "ok"
      catch e => pure ("error " ++ e.toString)
      let out ← IO.FS.readBinFile path
      IO.println (repr (left,right,result,if out == b then "target" else if out == sentinel then "sentinel" else "other"))
