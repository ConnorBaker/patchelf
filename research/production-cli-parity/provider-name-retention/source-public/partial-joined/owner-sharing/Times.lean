import ChangedProvider
import SharedCommand
open ProviderSource
#eval show IO Unit from do
 let dir : System.FilePath := (← IO.getEnv "PROVIDER_CASES").get!
 for f in ["coherent-29","partial-29"] do
  let bytes ← IO.FS.readBinFile (dir / f)
  let inputs := (bytes,"$ORIGIN/b".toUTF8,"libchoice.so".toUTF8,"VER_2".toUTF8)
  let (b,t,o,n) := inputs
  for shared in [false,true,true,false] do
   let start ← IO.monoMsNow
   let mut last := ByteArray.empty
   for _ in [:5] do
    let result := (if shared then sharedChanged else changedSource) b t o n 1 1 (List.replicate 7 31)
    last := (← IO.ofExcept result).val
   IO.println (f,shared,(← IO.monoMsNow)-start,hash last)
