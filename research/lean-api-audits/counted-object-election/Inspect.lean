import ObjectWitness
open Patchelf.Elf ClassView MappedPathSet CountedStored.Objects

def inspect (path : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile path
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "inapplicable"
  let nominal := s.view.sections.zipIdx.toList.all (fun row => decide (vacant s.view src row))
  let marker := structuredObjects src s
  let roles ← IO.ofExcept <| s.worlds.mapM fun (p,rs) => do
    let count ← rs.mapM fun r => return (← runtimeObjects src s r).length
    return (p,count)
  let obs ← IO.ofExcept (initialObjects src)
  IO.println s!"{path}: vacant={nominal} markers={marker} useful-objects={(qualify src [] s).isOk} mapped-counts={roles} memory={repr (obs.2.map fun w => w.2.map fun role => (role.1.map Prod.fst,role.2.map Prod.fst))}"

def main (paths : List String) : IO Unit := paths.forM fun p => inspect p
