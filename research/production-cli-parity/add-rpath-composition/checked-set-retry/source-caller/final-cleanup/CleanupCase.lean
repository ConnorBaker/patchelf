import RefusalCase
open Patchelf Elf CLI ClassView MappedPathSet AddPublication

def main (files : List String) : IO Unit := do
  for file in files do
    if file == "overlap" then
      checkOverlap file
      continue
    let src ← IO.FS.readBinFile file
    let dest := file ++ ".final"
    let c ← IO.ofExcept (cleanedOriginal src "x".toUTF8 file dest)
    let opts : Options := {outputPath:=some dest}
    let diff := (List.range c.bytes.size).filter fun i => c.storedBytes[i]? != c.bytes[i]?
    let role := String.intercalate "," <| (← IO.ofExcept (osPathPayloads c.bytes)).toList.filterMap fun (k,b) =>
      if k == 0x60000042 then some (reprStr b.toByteArray.data) else none
    let forged := c.bytes.set! 65626 88
    let ready := pathOrNeededBytes (setArgs c.raw dest file) opts src forged
    let observed := fun (d : ByteArray) => ((osPathPayloads d).toOption.map fun rows =>
      rows.map fun (k,b) => (k,b.toByteArray))
    IO.FS.writeBinFile dest "sentinel".toUTF8
    flagFile (addArgs "x".toUTF8 dest file) opts ⟨file⟩
    let written ← IO.FS.readBinFile dest
    unless written == c.bytes && observed src == observed written &&
      (retainRuntimeRelocations src written).isOk do throw (IO.userError "wrong final observation")
    IO.println s!"{file} bytes={written.size} cleanup={diff} os42=[{role}] forgedObserved={observed forged == observed src} forgedReady={match ready with | .ok _ => "accepted" | .error why => why}"
