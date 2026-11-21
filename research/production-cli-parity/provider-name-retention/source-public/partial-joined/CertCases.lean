import ChangedProvider
open Patchelf.Elf ProviderSource
def certCases (args : List String) : IO Unit := do
 let [folder,destination] := args | throw (IO.userError "expected input and output directories")
 let old := "libchoice.so".toUTF8
 for (file,k,mapped) in [("coherent-29",1,31),("partial-29",1,31),("split-index",0,8),("split-stored",0,41),("blocked",0,8),("coherent-29",0,31),("partial-29",2,31)] do
  let src ← IO.FS.readBinFile (folder++"/"++file)
  let changed := file.endsWith "-29"
  let text := (if changed then "$ORIGIN/b" else "$ORIGIN/a").toUTF8
  let name := (if changed then "VER_2" else "foo.so").toUTF8
  let codes := [31,31,31,mapped,mapped,mapped,mapped]
  let result := if changed then changedSource src text old name k k codes else sameSource src text old name k k codes
  match result with
  | .ok out =>
    IO.FS.writeBinFile (destination++"/"++file++"-"++toString k) out.val
    IO.println (file,k,"admitted",out.val.size)
  | .error why => IO.println (file,k,why,0)
#eval show IO Unit from do certCases [(← IO.getEnv "PROVIDER_CASES").getD "../provider-cases",(← IO.getEnv "PROVIDER_OUTPUTS").getD "certificate-outputs"]
