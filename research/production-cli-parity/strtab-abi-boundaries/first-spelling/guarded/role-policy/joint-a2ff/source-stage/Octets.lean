import CommandCertificate
open FirstStage Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "source ELF")
  let b ← IO.FS.readBinFile source
  let .ok original := parse b | throw (IO.userError "source parse")
  for mode in [false,true] do
    let mut qualified := 0
    let mut read := 0
    for i in [1:256] do
      let path := ByteArray.mk #[i.toUInt8]
      match command mode "dest" b path with
      | .error why => throw (IO.userError s!"unqualified octet {i}: {why}")
      | .ok _ => qualified := qualified+1
      let .ok (.bytes out) := replacePathRowsBytes (setOpts mode "dest") b original.elf path | throw (IO.userError "handler")
      let .ok (false,policy) := firstPathMeaning out (some (pathCode mode,path)) | throw (IO.userError "reopened")
      if !policy.isEmpty then throw (IO.userError "policy")
      read := read+1
    IO.println s!"tag={pathCode mode} originalFileCertificates={qualified} independentFreshReads={read}"
