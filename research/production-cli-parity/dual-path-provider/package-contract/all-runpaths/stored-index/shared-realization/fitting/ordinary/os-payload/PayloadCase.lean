import FittedPayload
open Patchelf Elf PackageRpath
def main (args : List String) : IO Unit := do
  let [source,dest] := args | throw (IO.userError "input destination")
  let src ← IO.FS.readBinFile source
  let out ← IO.ofExcept (Payload.apply {forceRpath := true} src "$ORIGIN/../lib".toUTF8)
  let before ← IO.ofExcept (ClassView.osPathPayloads src)
  let after ← IO.ofExcept (ClassView.osPathPayloads out.val.2)
  unless before == after do throw (IO.userError "ordered OS payload content differs")
  IO.FS.writeBinFile dest out.val.2
  IO.println s!"{before.size} ordered program payloads agree"
