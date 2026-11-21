import SinglePermit
import HeaderPermit
open Patchelf Elf ClassView CLI OsAbiCheck
#eval show IO Unit from do
  let some home ← IO.getEnv "HEADER_INPUTS" | throw (IO.userError "missing files")
  for file in ["original","section","pht","sht"] do
    let b ← IO.FS.readBinFile (home++"/"++file)
    for code in ([0,3] : List UInt8) do
      let old := (OsAbiCheck.resource b code).map (fun _ => ())
      let both := (OsAbiCheck.resource b code >>= fun c => (permitted c).map (fun _ => ()))
      let new := (SinglePermit.resource b code).map (fun _ => ())
      let setter := (view b >>= fun v => setClassOsAbi v b code).map (fun _ => ())
      IO.println s!"{file} {code} first={repr old} oldPair={repr both} single={repr new} setter={repr setter}"
