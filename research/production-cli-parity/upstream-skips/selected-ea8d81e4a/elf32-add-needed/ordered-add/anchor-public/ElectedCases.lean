import UsefulAdd
import Patchelf.Main
open Patchelf Elf ClassView OrderedAdd CLI
#eval show IO Unit from do
  for n in ["client","stripped","original-lld","original-gnu"] do
    let src ← IO.FS.readBinFile n
    let r := sourceAnchor src
    let name := "libfoo.so".toUTF8
    let dest := n++"-elected"
    let certified := AcceptedAdd.fromOriginal src name
    let rc ← _root_.main ["--add-needed","libfoo.so","--output",dest,n]
    let out ← IO.FS.readBinFile dest
    let raw := addDynamicNeededBytes src [name] 4096 false
    if n != "original-gnu" then unless certified.toOption.map Subtype.val == some out do throw (IO.userError "different computed file")
    let view ← IO.ofExcept (ClassView.view out)
    let roles ← IO.ofExcept (view.stringRoles out pathStringTag)
    let check := r.map (fun a => (a.check out [name]).isOk)
    IO.println s!"{n} elected={r.isSome} old={raw.isOk} sameAsOld={raw.toOption==some out} normal={rc} size={out.size} anchored={check} named={roles.length}"
