import ObjectProjection
open Patchelf.Elf ClassView NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args.head!
  let value ← IO.ofExcept (observedObjects src)
  for f in args.tail! do
    let dst ← IO.FS.readBinFile f
    let x ← IO.ofExcept (observedObjects dst)
    let some r ← IO.ofExcept (elect dst) | throw (IO.userError "unexpected class")
    IO.println s!"{f}: equal={value==x} locations={r.objects.map fun o => (o.file.map (·.pos),o.memory.pos,pageOrigin r.layers o.memory)}"
