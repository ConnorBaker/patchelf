import ReissuePublic
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
  for n in ["ordinary","add-needed-anchor","add-needed-anchor-stripped"] do
    for j in [2,3,8] do
      let src := "series/"++n++"."++toString (j-1)
      let name := if j%2==0 then "libbar.so" else "libfoo.so"
      let b ← IO.FS.readBinFile src
      let normal ← IO.FS.readBinFile ("series/"++n++"."++toString j)
      let q := (Reissue.base b).toOption.map fun x => (x.1.pos,x.1.len)
      match Reissue.publish b name.toUTF8 with
      | .error why => throw (IO.userError s!"{n} {j} {why}")
      | .ok x =>
        unless x.val == normal do throw (IO.userError "different public output")
        IO.println s!"{n} {j} fixed={q} bytes={x.val.size}"
