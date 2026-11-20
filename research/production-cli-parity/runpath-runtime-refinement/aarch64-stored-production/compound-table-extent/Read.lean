import Patchelf.CLI.Flags

open Patchelf.Elf Patchelf.CLI
open Patchelf.Elf.ClassView

def observations (source file : ByteArray) : String := Id.run do
  let valid := match validateBytes file with
    | .ok _ => "valid"
    | .error e => e.message
  match StoredRunpath.observe source, StoredRunpath.observe file with
  | .ok (_,before), .ok (refs,after) =>
    return s!"{valid}; paths={repr (refs.filter (fun row => pathTag row.1))}; names={after.size}; sameNames={before == after}"
  | _, .error e => return s!"{valid}; observer={e}"
  | .error e, _ => return s!"source observer={e}"

def main (args : List String) : IO Unit := do
  match args with
  | "emit" :: [input,output] =>
    let bytes ← IO.FS.readBinFile input
    let parsed ← IO.ofExcept ((parse bytes).mapError parseErrorMessage)
    let result ← IO.ofExcept ((replacePathRowsBytes {} bytes parsed.elf "libc.so.6".toUTF8).mapError CliError.message)
    let .bytes out := result | throw (IO.userError "expected path edit bytes")
    IO.FS.writeBinFile output out
  | "observe" :: input :: files =>
    let original ← IO.FS.readBinFile input
    for file in files do IO.println (observations original (← IO.FS.readBinFile file))
  | _ => throw (IO.userError "emit input output | observe original edited...")
