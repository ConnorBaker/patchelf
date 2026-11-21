import GrowthPackage
open Patchelf Elf ClassView Patchelf.Research.Growth PathProjection
def main (args : List String) : IO Unit := do
  let request :: files := args | throw (IO.userError "expected request and original source files")
  let raw ← IO.FS.readBinFile request
  for file in files do
    let src ← IO.FS.readBinFile file
    for force in [false,true] do
      let q ← IO.ofExcept (qualifyPublic src raw 4096 force)
      let out ← IO.FS.readBinFile (file++".out"++toString force)
      let a ← IO.ofExcept (namedStrings src)
      let b ← IO.ofExcept (directStrings src)
      let c ← IO.ofExcept (namedStrings out)
      let d ← IO.ofExcept (directStrings out)
      unless q.early.refs==a && kept b==kept a && (paths b).size==1 do
        throw (IO.userError "independent original direct conditions failed")
      IO.ofExcept (checkPathRoleRequest [a,b] [c,d] (some (if force then 15 else 29,raw)) [])
      IO.println s!"{System.FilePath.fileName file} {force} {src.size} {out.size} named+direct OK"
