import CertifiedFile

open Patchelf.CLI PackageRpath.Ordinary PackageRpath.Publication

def main (args : List String) : IO Unit := do
  let [file,request,output] := args | throw (IO.userError "expected original, literal request and fresh destination")
  let src ← IO.FS.readBinFile ⟨file⟩
  let text := request.toUTF8
  let cert ← IO.ofExcept (fromBytes src text)
  flagFile (forceArgs text output #[file]) (forceOptions output false) ⟨file⟩
  let actual ← IO.FS.readBinFile ⟨output⟩
  unless actual == cert.bytes do throw (IO.userError "published bytes differ from certified computation")
  IO.println s!"verified {actual.size} published bytes"
