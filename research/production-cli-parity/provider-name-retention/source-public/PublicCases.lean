import ProviderPublic
open ProviderSource
#eval show IO Unit from do
  let some dir ← IO.getEnv "PROVIDER_FIXTURES" | throw (IO.userError "fixture directory required")
  let dir : System.FilePath := dir
  for (file,code,ok) in [("split-index",8,true),("split-stored",41,true),("blocked",8,false),("split-index",41,false)] do
    let src ← IO.FS.readBinFile (dir/file)
    for request in [none,some "$ORIGIN/a".toUTF8] do
      let proof := fromSource src "libchoice.so".toUTF8 "foo.so".toUTF8 request [31,31,31,code,code,code,code]
      IO.println (file,code,request.isSome,match proof with | .ok _ => "admitted" | .error why => why)
      unless proof.isOk == ok do throw (IO.userError "unexpected source applicability")
