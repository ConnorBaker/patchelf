import UsefulAdd
import Patchelf.Main
open AcceptedAdd Patchelf Elf CLI
#eval show IO Unit from do
  for n in ["client","stripped"] do
    let b ← IO.FS.readBinFile n
    let tag := "libfoo.so".toUTF8
    let dest := n++".out"
    let rc ← _root_.main ["--add-needed","libfoo.so","--output",dest,n]
    let pub := fromOriginal b tag
    IO.println s!"{n} main={rc} qual={repr (pub.map (·.val.size))} compact={repr ((checkedAddLayout b tag 4096 true).map ByteArray.size)} sparse={repr ((checkedAddLayout b tag 4096 false).map ByteArray.size)}"
    let out ← IO.FS.readBinFile dest
    unless pub.toOption.map (·.val) == some out do throw (IO.userError "certificate disagrees")
