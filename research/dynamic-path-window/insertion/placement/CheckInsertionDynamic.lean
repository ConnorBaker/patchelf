import GapInsertion
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore DirectSpecification

/-- This diagnostic reads the result from bytes using its own ELF header. -/
private def observe (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) : Except String String := do
  let old ← DirectBoundary.readBoundary src
  let dst ← GapInsertion.constructReusing src old mode path
  let (order,header) ← runtimeHeader dst
  let programs ← readPrograms dst order header
  let actual ← SharedDynamicFormat.decode dynamicOwners dst order programs
  require (actual.entries.map entryMeaning == pathMeaning (some (mode,path)) (old.image.dynamic.entries.map entryMeaning))
    "different ordered entry meanings"
  let [dyn] := programs.filter (fun p => p.kind.val == 2) | throw "ambiguous DYNAMIC"
  let dynExtent ← mapExtent dst programs dyn.address.val dyn.fileSize.val
  return s!"live={actual.rows.length};dynamicOffset={dynExtent.offset};dynamicSize={dynExtent.size};poolOffset={actual.pool.offset};poolSize={actual.pool.size}"

def main (args : List String) : IO Unit := do
  let [input,flag,text] := args | throw (IO.userError "INPUT runpath|rpath TEXT")
  let mode ← match flag with
    | "rpath" => pure RequestedEffects.PathMode.rpath
    | "runpath" => pure RequestedEffects.PathMode.runpath
    | _ => throw (IO.userError "expected rpath or runpath")
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    match observe src mode ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error err => throw (IO.userError err)
  else throw (IO.userError "NUL")
