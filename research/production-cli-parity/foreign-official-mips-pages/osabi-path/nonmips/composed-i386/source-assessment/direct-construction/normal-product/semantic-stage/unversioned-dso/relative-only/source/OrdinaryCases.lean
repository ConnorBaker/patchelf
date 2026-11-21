import GroupedConstruction
open Patchelf Elf CLI ClassView I386Construction
def runCases : IO Unit := do
  let f ← IO.getEnv "ELF_INPUT"
  let some f := f | throw (IO.userError "ELF_INPUT required")
  let b ← IO.FS.readBinFile f
  for text in [".","$ORIGIN/libs"] do
    for linux in [false,true] do
      for force in [false,true] do
        match mainCommand b text linux force with
        | .ok out =>
          have _ := out.property.package
          have _ := out.property.retained.imports
          have _ := out.property.action (dest := "dest") (file := "input")
          let obs ← IO.ofExcept (i386Imports out.val)
          let orig ← IO.ofExcept (i386Imports b)
          unless obs==orig do throw (IO.userError "unequal imports")
          let dest := f++"."++toString linux++"."++toString force++"."++toString text.length
          IO.FS.writeBinFile dest out.val
          IO.println (text,linux,force,out.val.size,obs.length)
        | .error e => IO.println (text,linux,force,e)
#eval runCases
