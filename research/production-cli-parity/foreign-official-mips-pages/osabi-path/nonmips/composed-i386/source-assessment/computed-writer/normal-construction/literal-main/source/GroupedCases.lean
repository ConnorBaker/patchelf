import GroupedConstruction
open Patchelf Elf ClassView CLI GroupDispatch
private def run : IO Unit := do
  let some file ← IO.getEnv "I386_INPUT" | throw (IO.userError "I386_INPUT")
  let some dest ← IO.getEnv "I386_DEST" | throw (IO.userError "I386_DEST")
  let src ← IO.FS.readBinFile file
  let text := "$ORIGIN/libs"
  for (name,linux) in [("SYSV",false),("Linux",true)] do
    for force in [false,true] do
      let emitted ← IO.ofExcept (I386Construction.mainCommand src text linux force)
      for order in [false,true] do
        IO.FS.writeBinFile dest "sentinel".toUTF8
        let rc ← _root_.main (command order text name dest file force)
        unless rc==0 && (← IO.FS.readBinFile dest)==emitted.val do
          throw (IO.userError "ordinary command returned different bytes")
      IO.println (name, force, emitted.val.size, "both orders")
#eval run
