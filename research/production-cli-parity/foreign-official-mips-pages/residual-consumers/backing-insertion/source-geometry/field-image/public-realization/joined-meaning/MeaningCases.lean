import PublicFile
open Patchelf Elf ClassView Fields Patchelf.Research.Growth
set_option synthInstance.maxSize 2048
local instance : DecidableEq ObjectValue := inferInstance
deriving instance DecidableEq for MappedVersym.Lookup, VersionReference.Request, VersionReference.Binding
private def meaning (src raw out : ByteArray) : Except String (PLift (GrowthMeaning src raw out)) := do
  let ⟨refs,old⟩ ← observe (do (← view src).dynamicStrings src)
  let ⟨named⟩ ← evidence "linked paths" ((do (← view out).dynamicStrings out)=.ok (changed refs (visibleText raw)))
  let ⟨mapped⟩ ← evidence "direct paths" ((do runtimeStrings (← view out) out)=.ok (changed refs (visibleText raw)))
  let ⟨storage⟩ ← evidence "counted paths" (countedPaths out raw.size=.ok #[raw.push 0])
  let ⟨roles⟩ ← evidence "page roles" (retainMipsRoles src out (some (action raw))=.ok ())
  let ⟨objects,ob⟩ ← observe (mipsPathObjects src)
  let ⟨ob'⟩ ← evidence "objects" (mipsPathObjects out=.ok objects)
  let ⟨versions,ve⟩ ← observe (mipsPathVersions src)
  let ⟨after,read⟩ ← observe (mipsPathVersions out)
  let ⟨ve'⟩ ← @evidence "versions" (after=versions) (by
    apply @decEq _ ?_
    repeat' first | infer_instance | refine @instDecidableEqProd _ _ ?_ ?_ | refine @instDecidableEqList _ ?_)
  let ⟨rel⟩ ← evidence "relocations" (retainRuntimeRelocations src out=.ok ())
  return ⟨⟨⟨refs,old,named,mapped⟩,⟨1,by decide,storage⟩,roles,⟨objects,ob,ob'⟩,⟨versions,ve,ve' ▸ read⟩,rel⟩⟩

def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "original and alternate result file")
  let src ← IO.FS.readBinFile file
  let raw := "$ORIGIN/libs".toUTF8.push 0++"X".toUTF8
  let ⟨out,refinement,_⟩ ← IO.ofExcept (verifiedFile src raw 4096)
  let section_ ← IO.ofExcept ((← IO.ofExcept (view out)).section out ".comment")
  let pos := section_.file.pos
  unless out[pos]? == some 71 do throw (IO.userError "expected GCC producer comment")
  let alt := out.set! pos 103
  let ⟨_⟩ ← IO.ofExcept (meaning src raw alt)
  let ⟨different⟩ ← IO.ofExcept (evidence "distinct files" (out≠alt))
  have _ : setClassPath src raw true none 4096 false≠.ok alt := fun same => different (Except.ok.inj (refinement.symm.trans same))
  IO.FS.writeBinFile dest alt
  IO.println (pos,out.size,alt.size)
