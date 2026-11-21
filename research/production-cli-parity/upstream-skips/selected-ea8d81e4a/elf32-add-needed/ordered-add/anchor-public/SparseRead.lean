import UsefulAdd
open Patchelf Elf CLI ClassView OrderedAdd AcceptedAdd
#eval show IO Unit from do
  for file in ["inputs/ordinary","inputs/large"] do
    let src ← IO.FS.readBinFile file
    let some a := sourceAnchor src | throw (IO.userError "no election")
    let name := "libfoo.so".toUTF8
    let out ← IO.ofExcept (checkedAddLayout src name 4096 false (.some .first))
    unless (a.check out [name]).isOk do throw (IO.userError "fixed read")
    IO.println s!"{file} sparse={out.size} names=true"
