import TypedQualification
open Patchelf Elf ClassView I386Image CLI
def main (args : List String) : IO Unit := do
  let [file,request,page,dest] := args | throw (IO.userError "input request auto|page output")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let ⟨some s,old⟩ ← IO.ofExcept (getRead (pathNameSource src)) | throw (IO.userError "no original roles")
  let cfg : Options := {forceRpath:=true,pageSize:=page.toNat?}
  let out ← IO.ofExcept (TypedPlaced.qualify src request.toUTF8 cfg pe s old)
  IO.FS.writeBinFile dest out.val
  IO.println s!"original qualifies actual new typed constructor and public readback, {out.val.size}"
