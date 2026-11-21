import Joined
open Patchelf Elf ClassView StoredNeeded
#eval show IO Unit from do
  let some dir ← IO.getEnv "HEADER_INPUTS" | throw (IO.userError "missing fixtures")
  for name in ["original","section","pht","sht"] do
    let src ← IO.FS.readBinFile (dir++"/"++name)
    for code in ([0,3] : List UInt8) do
      for force in [false,true] do
        let old := (OsAbiCheck.source src "/nonexistent".toUTF8 force code).map (fun _ => ())
        let new := (OsAbiCheck.joined src "/nonexistent".toUTF8 force code).map fun r =>
          (emit (src.set! 7 code) r.p.source.ws)
        if let .ok out := new then
          IO.FS.writeBinFile (dir++s!"/qualified-{name}-{code}-{force}") out
        IO.println s!"{name}/{code}/{force} old={repr old} new={repr (new.map (·.size))}"
