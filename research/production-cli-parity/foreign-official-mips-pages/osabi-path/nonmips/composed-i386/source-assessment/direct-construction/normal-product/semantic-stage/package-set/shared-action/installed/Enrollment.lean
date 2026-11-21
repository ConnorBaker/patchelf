import Patchelf.Elf.PathRoleRequest
import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
private def run : IO Unit := do
  for (name,tag) in [("auxiliary",0x7ffffffd),("depaudit",0x6ffffefb)] do
    let src ← IO.FS.readBinFile ("../"++name++"-original")
    let out ← IO.FS.readBinFile ("../"++name++"-changed")
    let old ← IO.ofExcept (view src)
    let fresh ← IO.ofExcept (view out)
    let a ← IO.ofExcept (old.stringRoles src pathStringTag)
    let b ← IO.ofExcept (fresh.stringRoles out pathStringTag)
    let selected := fun (r : StringRefs) => r.filter (fun x => x.1==tag) |>.map Prod.snd
    unless a.length==3 && b.length==3 && a.all (fun r => selected r == #["libc.so.6".toUTF8]) &&
      b.all (fun r => selected r == #["puts".toUTF8]) do throw (IO.userError "unexpected role readings")
    let yes := checkPathStringRoles src out none [] stringRefTag
    let no := checkPathStringRoles src out none [] pathStringTag
    unless yes.isOk && !no.isOk do throw (IO.userError "wrong enrollment")
    IO.println s!"{name} three original libc.so.6, three changed puts; four=true nine=false"
#eval run
