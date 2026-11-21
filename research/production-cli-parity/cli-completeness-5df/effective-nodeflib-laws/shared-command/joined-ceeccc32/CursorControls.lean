import StandaloneProvider
open Patchelf Elf CLI ClassView NeededReplacement ProviderSource VersionWord.Joint
def checkFiles (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let active := (OrderedAdd.dependencyCursor src).map fun (q : Span) => (q.pos,q.len)
    let obj := (view src).map View.objType
    IO.println (file,obj,active)
    if file == "second" then
      let old := "libfoo.so".toUTF8
      let newName := "libbar.so".toUTF8
      let assess := do
        let o ← owner src
        let _ ← declined src old newName o.source o.elected 4096
        pure ()
      IO.println ("old-serial-fallback", repr (assess : Except String Unit))
#eval show IO Unit from do
  let env ← IO.getEnv "PROVIDER_CASES"
  checkFiles ((env.getD "second").splitOn " ")
