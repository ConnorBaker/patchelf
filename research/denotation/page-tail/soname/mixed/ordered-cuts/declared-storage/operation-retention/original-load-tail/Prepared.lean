import Patchelf.CLI.Flags
import Extensional
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace LoadTail

/-- Optional observation on the actual successful edited-byte preparation;
    each chosen context is evaluated on the selected bytes. -/
def prepared (a : FlagArgs) (opts : Options) (src proposed : ByteArray) (page : Nat) := do
  let result ← pathOrNeededBytes a opts src proposed
  return (result, ← agrees src result.1 .linuxMain page, ← agrees src result.1 .glibcOpened page)

end LoadTail
