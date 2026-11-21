import PublicFile
open Patchelf Elf ClassView Patchelf.Research.Growth

private def expected (refs : Array (Nat × ByteArray)) (mode : Nat) (visible : ByteArray) :=
  refs.map fun (k,n) => if k==15 || k==29 then (mode,visible) else (k,n)

private def watched (path : String) (originalTag : Nat) (tagByte : Bool) : IO Unit := do
  let src ← IO.FS.readBinFile path
  let raw := "$ORIGIN/libss".toUTF8
  for force in [false,true] do
    let tag := if force then 15 else 29
    let selected := setClassPath src raw force none 4096 false
    let certified := verifiedFile src raw 4096 force
    match certified,selected with
    | .ok ⟨file,_⟩,.ok out =>
      unless tagByte && tag==originalTag && file==out &&
        (← IO.ofExcept (mipsPathObjects src))==(← IO.ofExcept (mipsPathObjects out)) do
        throw (IO.userError "tag or object value changed")
      IO.println (tag,"success",file.size)
    | .error qualifier,.error setter =>
      unless !tagByte || tag != originalTag do throw (IO.userError s!"unexpected rejection: {qualifier}, {setter}")
      IO.println (tag,qualifier,setter)
    | _,_ => throw (IO.userError "qualification and selected result diverge on the object witness")

def main (args : List String) : IO Unit := do
  if let ["watch",path,tag,cell] := args then
    return ← watched path tag.toNat! (cell=="tag")
  let [path,stem] := args | throw (IO.userError "source and output stem")
  let src ← IO.FS.readBinFile path
  let old := "/nonexistent".toUTF8
  let runpath ← IO.ofExcept (setClassPath src old false none 4096 false)
  IO.FS.writeBinFile (stem++".source-runpath") runpath
  for (kind,input,initial) in [("r",src,15),("u",runpath,29)] do
    let v ← IO.ofExcept (view input)
    let refs ← IO.ofExcept (v.dynamicStrings input)
    unless (refs.filter fun (k,_) => k==15 || k==29)==#[(initial,old)] do throw (IO.userError "original path")
    let objects ← IO.ofExcept (mipsPathObjects input)
    let versions ← IO.ofExcept (mipsPathVersions input)
    for (which,raw,visible) in [("same-visible",old.push 0 ++ "X".toUTF8,old),
        ("different","$ORIGIN/libss".toUTF8,"$ORIGIN/libss".toUTF8)] do
      for force in [false,true] do
        let tag := if force then 15 else 29
        let ⟨out,_⟩ ← IO.ofExcept (verifiedFile input raw 4096 force)
        let w ← IO.ofExcept (view out)
        unless (← IO.ofExcept (setClassPath input raw force none 4096 false))==out &&
          (← IO.ofExcept (w.dynamicStrings out))==expected refs tag visible &&
          (← IO.ofExcept (runtimeStrings w out))==expected refs tag visible &&
          (← IO.ofExcept (countedPaths out raw.size))==#[raw.push 0] &&
          (← IO.ofExcept (mipsPathObjects out))==objects &&
          (← IO.ofExcept (mipsPathVersions out))==versions do
          throw (IO.userError "source-certified file effect")
        let _ ← IO.ofExcept (retainMipsRoles input out (some fun rs => expected rs tag visible))
        let _ ← IO.ofExcept (retainRuntimeRelocations input out)
        IO.FS.writeBinFile (stem++"."++kind++"."++which++(if force then ".forced" else ".ordinary")) out
