import PublicRole
open Patchelf Elf ClassView Fields Patchelf.Research.Growth
def run (src raw : ByteArray) (dest : String) : IO Unit := do
  let ⟨ready,⟨out,meaning⟩⟩ ← IO.ofExcept (pathFromSource src raw 4096)
  let actual ← IO.ofExcept (setClassPath src raw true none 4096 false)
  unless out==actual do throw (IO.userError "dependent realization differs from the complete public setter")
  let _ := meaning
  IO.FS.writeBinFile dest out
  IO.println (ready.choice.plan.advance,raw.size,(visibleText raw).size,out.size)
def main (args : List String) : IO Unit := do
  let [file,mode,destBase] := args | throw (IO.userError "source, kind and output destBase")
  let src ← IO.FS.readBinFile file
  if mode="main" then
    run src "/nonexistent:$ORIGIN/libs".toUTF8 (destBase++".normal")
    for tag in ["X","Y"] do run src ("$ORIGIN/libs".toUTF8.push 0++tag.toUTF8) (destBase++"."++tag)
    let .error why := qualifyPublic src "/nonexistent".toUTF8 4096 | throw (IO.userError "slot identity admitted as growth")
    unless why=="source fast-path conditions" && (← IO.ofExcept (setClassPath src "/nonexistent".toUTF8 true none 4096 false))==src do
      throw (IO.userError ("earlier slot identity: "++why))
    IO.println ("earlier slot identity",why)
  else
    let raw := "$ORIGIN/libss".toUTF8
    let x ← IO.ofExcept (ready src raw 4096)
    let _ ← IO.ofExcept (originalRoles x)
    let _ ← IO.ofExcept (objectAndRelocation x)
    let .error why := qualifyPublic src raw 4096 | throw (IO.userError "REL provider unexpectedly in version source profile")
    unless why=="unsupported hash, version or relocation profile" do throw (IO.userError why)
    let b ← IO.ofExcept (setClassPath src raw true none 4096 false)
    IO.FS.writeBinFile (destBase++".provider") b
    IO.println ("provider version profile",why,src.size,b.size)
