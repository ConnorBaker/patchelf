import PublicFile
open Patchelf Elf ClassView Fields Patchelf.Research.Growth
private def paths (b : ByteArray) := (do let v ← view b; pure (←v.dynamicStrings b,←runtimeStrings v b) : Except String _)
private def reroute (out raw : ByteArray) : IO Unit := do
  let w ← IO.ofExcept (view out)
  let dyn ← IO.ofExcept (w.section out ".dynamic")
  let pool ← IO.ofExcept (w.section out ".dynstr")
  let rows ← IO.ofExcept (w.format.rows out dyn.file)
  let i ← IO.ofExcept (replacementRow rows ⟨pool.file.bytes out⟩ none raw)
  let refs ← IO.ofExcept (paths out)
  let suffix := pool.file.pos+pool.file.len-(raw.size+1)
  for tag in ["X","Y"] do
    let other := "$ORIGIN/libs".toUTF8.push 0 ++ tag.toUTF8
    let copied := (other.push 0).copySlice 0 out (pool.file.pos+5) (other.size+1)
    let redirected ← IO.ofExcept (w.format.put copied w.format.dynamic (dyn.file.pos+i*w.format.dynamic.size) .value 5)
    let elected ← IO.ofExcept (countedPaths redirected raw.size)
    unless (← IO.ofExcept (paths redirected))==refs && redirected.extract suffix (suffix+raw.size+1)==raw.push 0 &&
      elected==#[other.push 0] && (elected==#[raw.push 0])==(tag=="X") do throw (IO.userError "counted alias control")
    IO.println (tag,5,suffix-pool.file.pos,elected==#[raw.push 0])
def main (args : List String) : IO Unit := do
  let [file,mode,dest] := args | throw (IO.userError "input kind output stem")
  let src ← IO.FS.readBinFile file
  let accept := fun (raw : ByteArray) (name : String) => do
    let ⟨out,law⟩ ← IO.ofExcept (verifiedFile src raw 4096)
    let _ := law
    let physical ← IO.ofExcept (countedPaths out raw.size)
    unless physical==#[raw.push 0] && (← IO.ofExcept (setClassPath src raw true none 4096 false))==out do throw (IO.userError "file result")
    IO.FS.writeBinFile (dest++"."++name) out
    IO.println (name,out.size,physical.size)
    if name=="X" then reroute out raw
  if mode=="main" then
    accept "/nonexistent:$ORIGIN/libs".toUTF8 "normal"
    for k in ["X","Y"] do accept ("$ORIGIN/libs".toUTF8.push 0 ++ k.toUTF8) k
    let .error why := verifiedFile src "/nonexistent".toUTF8 4096 | throw (IO.userError "earlier identity qualified")
    unless why=="source fast-path conditions" do throw (IO.userError why)
  else
    let .error why := verifiedFile src "$ORIGIN/libss".toUTF8 4096 | throw (IO.userError "provider qualified")
    unless why=="unsupported hash, version or relocation profile" do throw (IO.userError why)
    IO.println why
