import QualifiedCleanup
open Patchelf.Research.VerdefPath

def main (args : List String) : IO UInt32 := do
  if args.length != 2 then throw <| IO.userError "expected ordinary and alias fixture paths"
  for (path,want) in args.zip [true,false] do
    let src ← IO.FS.readBinFile path
    match sourceInput src with
    | .error msg => throw <| IO.userError s!"{path}: source error {msg}"
    | .ok a =>
      let away := !a.defs.names.any fun (off,_) => a.hits src off
      let accepted := (qualify? src "/new".toUTF8 false).isOk
      let reads := (qualifyReads? src "/new".toUTF8 false).isOk
      let packet := (sourcePacket? src "/new".toUTF8 false).isOk
      let selection := (sourceSelection? a src).isOk
      let certified := (certifiedCleanup? src "/new".toUTF8 false 65536).isOk
      unless accepted == want && reads == want && packet == want && certified == want && selection && away == want do
        throw <| IO.userError "source fixture qualification differs"
      IO.println s!"{path}: namesAway={away}, qualified={accepted}, reads={reads}, packet={packet}, selection={selection}, certified={certified}, oldBytes={a.old.size}, definitions={a.defs.names.size}"
  return 0
