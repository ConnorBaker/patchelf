import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [src,req,out] := args | throw (IO.userError "expected source, request, output")
  let text ← IO.FS.readBinFile req
  let before ← IO.ofExcept (pathNameSource (← IO.FS.readBinFile src))
  let after ← IO.ofExcept (pathNameSource (← IO.FS.readBinFile out))
  let some a := before | throw (IO.userError "missing source roles")
  let some b := after | throw (IO.userError "missing result roles")
  let flatten (s : PathNameSource) := s.linked.toList ++ s.worlds.flatMap Prod.snd
  let paths (r : PathNameRole) := r.strings.filter fun x => x.1 == 15 || x.1 == 29
  let old := (flatten a).map paths
  let fresh := (flatten b).map paths
  unless !fresh.isEmpty && fresh.length == old.length && fresh.all (· == #[(15,some text)]) &&
      (old.zip fresh).all (fun (x,y) => x != y) && a.meaning.withoutPaths == b.meaning.withoutPaths do
    throw (IO.userError "path/nonpath observation disagreed")
  IO.println s!"{old.length} elected role occurrences changed to requested RPATH; nonpath meaning equal"
