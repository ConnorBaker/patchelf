import WireValidation
open Patchelf Elf
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let e ← IO.ofExcept ((parseImage b).mapError reprStr)
    let some zero := e.sections[0]? | throw (IO.userError "no section zero")
    let payload := match zero.content with | .raw _ _ s => s | _ => ByteArray.empty
    IO.println s!"{System.FilePath.fileName file} type={repr zero.type} offset={zero.offset.val} length={payload.size} first={repr payload[0]?} dynstrIdx={repr e.dynstrIdx} dynstr={e.dynstr.isSome} valid={repr (validateBytes b)}"
