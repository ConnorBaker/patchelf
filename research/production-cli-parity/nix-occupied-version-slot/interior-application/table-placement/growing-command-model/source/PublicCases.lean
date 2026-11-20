import GrowingPublic
open FixedOrigin.Normal
def main (files : List String) : IO Unit := do
  let some dir ← IO.getEnv "GROWING_CERTIFIED_OUTPUT" | throw (IO.userError "missing output directory")
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
  for (file,i) in files.zipIdx do
    let src ← IO.FS.readBinFile file
    match sourceAdmission src text with
    | .error msg => IO.println (repr (i,"refused",msg))
    | .ok a =>
      let p := a.layout
      let r := p.a.r
      let out := p.out
      IO.FS.writeBinFile (System.FilePath.mk dir / (toString i ++ ".elf")) out
      IO.println (repr (i,"admitted",out.size,r.start,r.stop,src.extract r.start r.stop == out.extract r.start r.stop))
