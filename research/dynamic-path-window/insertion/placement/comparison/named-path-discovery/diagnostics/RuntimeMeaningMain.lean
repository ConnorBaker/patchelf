import RuntimeEntryMeaning
open ElfDenotation Growth Growth.FormatSpec LocalRoles.RoleCore DirectSpecification
private def inspect (source target : Buffer) (mode : RequestedEffects.PathMode) (path : Text) : Except String String := do
  let old ← runtimeEntries source
  let actual ← runtimeEntries target
  let expected := pathMeaning (some (mode,path)) old
  let summarize := fun entries : List EntryMeaning => entries.map fun e => (e.tag,e.text.map (fun t => t.val),e.scalar)
  return s!"sourceCount={old.length};targetCount={actual.length};orderedEqual={decide (expected=actual)};expected={repr (summarize expected)};actual={repr (summarize actual)}"
def main (args : List String) : IO Unit := do
  let [input,output,kind,text] := args | throw (IO.userError "SOURCE TARGET MODE TEXT")
  let mode ← match kind with
    | "runpath" => pure RequestedEffects.PathMode.runpath
    | "rpath" => pure RequestedEffects.PathMode.rpath
    | _ => throw (IO.userError "mode")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let target := Buffer.ofByteArray (← IO.FS.readBinFile output)
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match inspect source target mode ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error error => IO.println s!"error:{error}"
  else throw (IO.userError "NUL")
