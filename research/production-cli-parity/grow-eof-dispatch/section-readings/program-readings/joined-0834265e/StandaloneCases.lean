import Standalone
open Patchelf Elf CLI ClassView
def cases : IO Unit := do
  let some dir ← IO.getEnv "ELF_FILES" | throw (IO.userError "missing ELF_FILES")
  for file in ["main.elf","absent.so","libconsumer.so"] do
    let src ← IO.FS.readBinFile (dir++"/"++file)
    let req := if file == "libconsumer.so" then "." else "$ORIGIN/libs"
    for force in [false,true] do
      let emitted ← IO.FS.readBinFile (dir++"/"++file++"-"++(if req=="." then "." else "s")++"-"++(if force then "1" else "0")++"-candidate")
      let old ← IO.ofExcept (i386Imports src)
      let new ← IO.ofExcept (i386Imports emitted)
      unless old == new do throw (IO.userError "changed import observations")
      let uses := new.map fun (d,uses) => (d.length,match uses with | .inl xs => xs.size | .inr xs => xs.size)
      match OrdinaryI386.standalone src req force with
      | .ok wit =>
        have _ := wit.property.retained.imports
        have _ := wit.property.package.roles
        have _ := wit.property.action (dest:="dest") (file:="input")
        unless wit.val==emitted && file != "libconsumer.so" do throw (IO.userError "different public output")
        IO.println (file,force,uses,"certified",emitted.size)
      | .error e =>
        unless file=="libconsumer.so" do throw (IO.userError e)
        IO.println (file,force,uses,e,emitted.size)
#eval cases
