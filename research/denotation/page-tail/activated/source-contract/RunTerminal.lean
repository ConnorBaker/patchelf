import TerminalMove
def main (args : List String) : IO Unit := do
  let [src,request,dest] := args | throw (IO.userError "source request output")
  let bytes ← IO.FS.readBinFile src
  let out ← IO.ofExcept (ImagePublic.terminal bytes request.toUTF8)
  IO.FS.writeBinFile dest out.val
  IO.println s!"original resources imply normal moved-pool success and public preparation, {out.val.size} bytes"
