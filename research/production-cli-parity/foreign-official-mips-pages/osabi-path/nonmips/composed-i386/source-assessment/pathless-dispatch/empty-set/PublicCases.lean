import EmptyPublic
open Patchelf Elf ClassView CLI GroupDispatch
private def run : IO Unit := do
  let some dest ← IO.getEnv "I386_DEST" | throw (IO.userError "I386_DEST")
  for input in ["I386_INPUT","I386_ONE"] do
    let some path ← IO.getEnv input | throw (IO.userError input)
    let src ← IO.FS.readBinFile path
    for (name,code) in [("SYSV",(0:UInt8)),("Linux",3)] do
      for force in [false,true] do
        let _ ← IO.ofExcept (PoolAppend.Empty.command src (name=="Linux") force)
        for order in [false,true] do
          IO.FS.writeBinFile dest "sentinel".toUTF8
          let rc ← _root_.main (command order "" name dest path force)
          let b ← IO.FS.readBinFile dest
          unless rc==0 && b==src.set! 7 code do throw (IO.userError "grouped output")
        IO.println (input,name,force,"source proof and both orders",src.size)
#eval run
