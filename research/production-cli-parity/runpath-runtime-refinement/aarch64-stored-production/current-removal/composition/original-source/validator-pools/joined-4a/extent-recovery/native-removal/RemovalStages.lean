import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO UInt32 := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let .ok v := ClassView.view src | return 2
    let ds := (v.sections.find? (·.kind == 6)).map (·.link)
    let ss := (v.sections.find? (·.kind == 11)).map (·.link)
    let explicitPools := (ds.bind fun i => ss.map fun j => (validateBytesAtPools src i j).isOk)
    IO.println s!"{file}\tparse={(parse src).isOk}\timage={(parseImage src).isOk}\tvalid={(validateBytes src).isOk}\tpools={repr explicitPools}\tpreferred={(ClassView.StoredRunpath.removePreferred src).isOk}\tstoredNative={storedPathNative src}\tnoCache={((StoredNeeded.noRuntimeCache src.size).run src).isOk}"
  return 0
