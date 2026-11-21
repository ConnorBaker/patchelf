import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView OrderedAdd
#eval show IO Unit from do
  for file in ["bad-need","small-pool","larger-pool","shift-pool","unmapped-pool","bad-roles-and-pool","ordinary"] do
    let src ← IO.FS.readBinFile ("inputs/"++file)
    for anchor in [none,some Prefix.first] do
      match prepareLayout src "libfoo.so".toUTF8 4096 true anchor with
      | .ok p => IO.println s!"{file} {anchor.isSome} OK {p.image.out.size}"
      | .error msg => IO.println s!"{file} {anchor.isSome} {msg}"
