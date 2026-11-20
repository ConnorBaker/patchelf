import OriginalGap
open Patchelf Patchelf.CLI Patchelf.Elf FileTrailer FixedOrigin
def main (argv : List String) : IO Unit := do
  let dest ← IO.getEnv "GAP_OUTPUT"
  for (f,i) in argv.zipIdx do
    let src ← IO.FS.readBinFile f
    let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
    let opts : Options := {}
    match original opts src text with
    | .error msg => IO.println (repr (f,"refused",msg))
    | .ok _ =>
      let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
      let .bytes raw ← IO.ofExcept ((replacePathRowsBytes opts src e text).mapError reprStr)
        | throw (IO.userError "expected byte result")
      let out ← IO.ofExcept (restore src e (split src e) raw)
      let t := (← IO.ofExcept ((parse out).mapError reprStr)).elf
      let ps ← IO.ofExcept (pathProgramPayloads src e)
      let qs ← IO.ofExcept (pathProgramPayloads out t)
      let windows := (gaps src e).map fun r => (r.start,r.stop,src.extract r.start r.stop == out.extract r.start r.stop)
      IO.println (repr (f,"admitted",out.size,windows,ps.map (fun (ty,fl,bs) => (ty,fl,bs.size)),ps == qs))
      if let some dir := dest then IO.FS.writeBinFile (dir ++ "/" ++ toString i ++ ".elf") out
