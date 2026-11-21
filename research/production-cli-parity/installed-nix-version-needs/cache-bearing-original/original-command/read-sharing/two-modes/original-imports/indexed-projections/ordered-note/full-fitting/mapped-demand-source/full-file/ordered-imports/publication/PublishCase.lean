import VersionedPublication
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [file,request,dest,mode] := args | throw (IO.userError "original request output mode")
  let src ← IO.FS.readBinFile file
  let some text := String.fromUTF8? (← IO.FS.readBinFile request) | throw (IO.userError "invalid request")
  let ⟨writes,_⟩ ← IO.ofExcept (VersionedPublication.admitted (mode=="forced") src text dest file)
  IO.FS.writeBinFile dest (emit src writes)
