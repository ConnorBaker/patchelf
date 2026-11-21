import PublicFile
open Patchelf Elf ClassView Patchelf.Research.Growth

def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "source and destination prefix")
  let old := "/nonexistent".toUTF8
  let raw := old.push 0 ++ "X".toUTF8
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let refs ← IO.ofExcept (v.dynamicStrings src)
  unless refs.any (fun (t,n) => pathTag t && n==old) &&
    !(refs.any (fun (t,n) => pathTag t && n==raw)) do throw (IO.userError "counted shortcut")
  unless (← IO.ofExcept (setClassPath src old true none 4096 false))==src do throw (IO.userError "same-tag identity")
  let retagged ← IO.ofExcept (setClassPath src old false none 4096 false)
  let rw ← IO.ofExcept (view retagged)
  let expected := refs.map fun (k,n) => if pathTag k then (29,n) else (k,n)
  unless (← IO.ofExcept (rw.dynamicStrings retagged)) == expected &&
    (← IO.ofExcept (runtimeStrings rw retagged)) == expected do throw (IO.userError "same-spelling retag")
  IO.FS.writeBinFile (dest++".same") retagged
  let ⟨certified,_⟩ ← IO.ofExcept (verifiedFile src raw 4096)
  for force in [false,true] do
    let out ← IO.ofExcept (setClassPath src raw force none 4096 false)
    let expected := refs.map fun (k,n) => if pathTag k then (if force then 15 else 29,old) else (k,n)
    let w ← IO.ofExcept (view out)
    unless (← IO.ofExcept (w.dynamicStrings out)) == expected && (← IO.ofExcept (runtimeStrings w out))==expected &&
      (← IO.ofExcept (countedPaths out raw.size)) == #[raw.push 0] && (!force || certified==out) do
      throw (IO.userError "counted request or linked/direct visible spelling disagrees")
    IO.FS.writeBinFile (dest++(if force then ".forced" else ".ordinary")) out
  let two := #[(15,0),(29,2)]
  let bytes := "a".toUTF8.push 0 ++ old.push 0
  let both ← IO.ofExcept (refStrings bytes two)
  unless both.any (fun (k,n) => pathTag k && n==old) && 1<old.size do throw (IO.userError "missing second source match")
  let .error _ := replacementRow two ⟨bytes⟩ none old | throw (IO.userError "two-path selector accepted")
