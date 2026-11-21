import I386Process
open Patchelf Elf ClassView StoredNeeded CLI GroupDispatch ClassLiteral
#eval (do
 let dir ← IO.getEnv "I386_DIR" <&> (·.get!)
 for file in ["upstream","split","direct","abi-active-7","abi-active-8","split-PHT","double","cache"] do
  for abi in ["SYSV","Linux"] do
   for force in [true,false] do
    let dest := dir++"/"++file++abi
    IO.FS.writeBinFile dest "sentinel".toUTF8
    let result ← _root_.main (command false "$ORIGIN/libs" abi dest (dir++"/"++file) force)
    IO.println (file,abi,force,result,(← IO.FS.readBinFile dest).size)
 : IO Unit)
