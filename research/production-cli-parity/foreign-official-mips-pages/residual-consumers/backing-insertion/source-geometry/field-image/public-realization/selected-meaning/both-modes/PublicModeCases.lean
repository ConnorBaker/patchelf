import PublicFile
open Patchelf Elf ClassView Patchelf.Research.Growth
private def paths (b : ByteArray) := (do let v ← view b; pure (←v.dynamicStrings b,←runtimeStrings v b) : Except String _)
def main (args : List String) : IO Unit := do
  let [file,request,dest] := args | throw (IO.userError "input request output-stem")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  for force in [true,false] do
    let ⟨out,_⟩ ← IO.ofExcept (verifiedFile src text 4096 force)
    let actual ← IO.ofExcept (setClassPath src text force none 4096 false)
    unless out==actual do throw (IO.userError "actual normal caller differs")
    unless (←IO.ofExcept (countedPaths out text.size))==#[text.push 0] do throw (IO.userError "counted storage differs")
    IO.FS.writeBinFile (dest++toString force) out
    IO.println (force,src.size,out.size,←IO.ofExcept (paths out))
