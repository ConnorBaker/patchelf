import CheckedGapInsertion
open ElfDenotation Growth DirectBoundary LocalRoles RoleCore InsertionContext NameOnly.RuntimeCore
def main (args : List String) : IO Unit := do
  let source :: targets := args | throw (IO.userError "source files")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile source)
  let before ← IO.ofExcept (readBoundary src)
  let old ← IO.ofExcept (watch src before)
  let expected ← IO.ofExcept (mapExtent src before.image.programs old.address old.size)
  for t in targets do
    let dst := Buffer.ofByteArray (← IO.FS.readBinFile t)
    let after ← IO.ofExcept (readBoundary dst)
    let actual ← IO.ofExcept (mapExtent dst after.image.programs old.address old.size)
    let next := (watch dst after).map fun x => (x.address,x.size)
    let observed := (observe dst after old).map fun v => v.watched.size
    IO.println (repr (t,old.address,old.size,extentBytes expected == extentBytes actual,next,observed))
