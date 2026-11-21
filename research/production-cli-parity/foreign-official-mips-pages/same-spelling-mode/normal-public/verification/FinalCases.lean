import PublicFile
open Patchelf Elf ClassView ModeCommand

def FinalCases.run (base dest : String) : IO Unit := do
 let files := ["fixtures/free.elf","fixtures/occupied.elf","fixtures/provider.elf.prepared","fixtures/provider.elf.occupied","special/split-order","special/two-active","special/watch-high","special/watch-low"]
 for file in files do
  let src ← IO.FS.readBinFile (base++"/"++file)
  let v ← IO.ofExcept (view src)
  let refs ← IO.ofExcept (v.dynamicStrings src)
  let some (_,text) := refs.find? (fun (k,_)=>pathTag k) | throw (IO.userError "no path")
  for force in [false,true] do
   let name := (file.replace "/" "-")++s!"-{force}"
   match verifiedFile src text force with
   | .ok out =>
    IO.FS.writeBinFile (dest++"/"++name) out.val
    IO.println s!"{name}: ok"
   | .error e => IO.println s!"{name}: {e}"
#eval FinalCases.run "../inputs" "../outputs"
