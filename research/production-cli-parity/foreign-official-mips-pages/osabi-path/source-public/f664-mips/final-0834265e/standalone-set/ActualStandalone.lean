import PublicFile
import Patchelf.Main
open Patchelf Elf ClassView ModeCommand

def StandaloneActual.run (base dest : String) : IO Unit := do
 let files := ["fixtures/free.elf","fixtures/occupied.elf","fixtures/provider.elf.prepared","fixtures/provider.elf.occupied","special/split-order","special/two-active","special/watch-high","special/watch-low"]
 let mut count := 0
 for file in files do
  let source := base++"/"++file
  let src ← IO.FS.readBinFile source
  let v ← IO.ofExcept (view src)
  let refs ← IO.ofExcept (v.dynamicStrings src)
  let some (_,text) := refs.find? (fun (k,_)=>pathTag k) | throw (IO.userError "no path")
  for force in [false,true] do
   match verifiedFile src text force with
   | .error _ => pure ()
   | .ok out =>
    let dst := dest++"/"++(file.replace "/" "-")++s!"-{force}-actual"
    let rc ← _root_.main ((if force then ["--force-rpath"] else []) ++ ["--output",dst,"--set-rpath",String.fromUTF8! text,source])
    unless rc==0 do throw (IO.userError s!"actual failed {file} {force}")
    unless (← IO.FS.readBinFile dst)==out.val do throw (IO.userError "actual bytes differ")
    unless (← IO.FS.readBinFile source)==src do throw (IO.userError "original changed")
    count := count+1
 IO.println s!"{count} actual ordinary standalone Main publications exact"
#eval StandaloneActual.run "../inputs" "../outputs"
