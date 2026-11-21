import UsefulAdd
import Patchelf.Main
open Patchelf Elf ClassView OrderedAdd AcceptedAdd
#eval show IO Unit from do
  let some dir ← IO.getEnv "BATCH_ADD_BOUNDS" | throw (IO.userError "missing boundary fixtures")
  for (key,compact) in [("below",false),("exact",true)] do
    let input := dir++"/"++key
    let dest := dir++"/"++key++".out"
    let b ← IO.FS.readBinFile input
    let cs := OrderedAdd.prepareLayout b "libbar.so".toUTF8 4096 true ["libfoo.so".toUTF8]
    unless cs.isOk == compact do throw (IO.userError "wrong first choice")
    let x ← IO.ofExcept (fromPair b "libfoo.so".toUTF8 "libbar.so".toUTF8)
    unless (← _root_.main ["--output",dest,"--add-needed","libfoo.so","--add-needed","libbar.so",input])==0 &&
        (← IO.FS.readBinFile dest) == x.val do throw (IO.userError "published bytes differ")
    IO.println s!"{key} compact={compact} bytes={x.val.size}"
