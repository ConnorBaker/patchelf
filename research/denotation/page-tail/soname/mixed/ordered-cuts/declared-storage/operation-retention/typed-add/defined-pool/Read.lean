import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI ClassView.MappedPathSet
def main (args : List String) : IO Unit := do
  let [src,dst] := args | return
  let b ← IO.FS.readBinFile src
  let t ← IO.FS.readBinFile dst
  let raw := "$ORIGIN/../lib".toUTF8
  let some s ← IO.ofExcept (pathNameSource b) | return
  let some u ← IO.ofExcept (pathNameSource t) | return
  let eq := fun (n : String) (v : Except String Bool) => IO.println s!"{n}={repr v}"
  eq "requested-occurrence" ((PathOccurrences.checkCounted b s u raw true).map (fun _ => true))
  eq "all-strings-symbols" (do return normalize u.meaning == (← PathOccurrences.goal b s raw true))
  eq "policies" (.ok (policies s == policies u))
  eq "definitions" (do return (← readVersionDefinitions b).retained (← readVersionDefinitions t))
  eq "need-records" (do return (← PathVersionNeeds.atSource b s) == (← PathVersionNeeds.atSource t u))
  eq "import-bindings" (do return (← PathVersionNeeds.importsAt b s (← PathVersionNeeds.atSource b s)) ==
    (← PathVersionNeeds.importsAt t u (← PathVersionNeeds.atSource t u)))
  eq "mapped-relocations" ((retainRuntimeRelocations b t).map (fun _ => true))
  let x ← IO.ofExcept (initialObjectsAt b s)
  let y ← IO.ofExcept (initialObjectsAt t u)
  eq "linked-object-ordinals-bytes" (.ok (x.1 == y.1))
  eq "mapped-object-ordinals-bytes" (.ok (x.2 == y.2))
  eq "raw-object-values-without-table-ordinal" (.ok ((x.1.map (·.2)) == (y.1.map (·.2))))
  eq "typed-owned-objects" ((retainObjectValues b t x y).map (fun _ => true))
  eq "start" ((retainStartupTable b t none).map (· == t))
  eq "os-payload" (do return (← osPathPayloads b) == (← osPathPayloads t))
  eq "dyn-note" ((checkMappedNotes (← IO.ofExcept ((parse b).mapError parseErrorMessage)).elf b t).map (fun _ => true))
  eq "initial-ranges" (do InitialLoadTail.retain (← InitialLoadTail.fromImage b) u.view t; return true)
