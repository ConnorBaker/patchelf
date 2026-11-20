import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

def baseAt (e : ElfFile) :=
  relocatedTableBase? e (maxPtLoadAlign e.phdrs) (currentFileEnd e) (maxPtLoadVaddrEnd e.phdrs)

def check (bytes actual : ByteArray) : Except String String := do
  let parsed ← (parse bytes).mapError reprStr
  let e := parsed.elf
  let v ← (Adapter.ofElfFile e).mapError reprStr
  let path := ("/lib/" ++ String.ofList (List.replicate 200 'r')).toUTF8
  let defs := match h : ClassView.readVersionDefinitions bytes with
    | .ok defs => some (⟨defs,h⟩ : ClassView.SourceDefinitions bytes)
    | .error _ => none
  if h : v.dynamic.isSome then
    let edited := Adapter.toElfFile e (replacePathBytes bytes e v false path h defs)
    let placed := (PoolGrowth.extend? e edited).getD edited
    let placed := (coverDynamicGrowth? bytes e placed).getD placed
    let prepared := syncDtStrszInFile placed
    let attempt := fun shared => prepLayoutForEncodeWith none prepared (lostMappings e placed)
      (fun target => syncDtAddrTagsInFile target (placedAddress e target)) shared
    let compact := attempt false
    let shared := attempt true
    let compEq := encodeBody compact == actual
    let sharedEq := encodeBody shared == actual
    let encoded := encodeEditWith none e edited (some bytes)
    let normalEq := encoded == actual
    let src := ProgramEditSource.ofInput bytes parsed
    let parts := FileTrailer.split bytes e
    let stepped ← (src.step encoded true).mapError CliError.message
    let restored ← FileTrailer.restore bytes e parts stepped.bytes
    let finish := fun out => do
      let next ← (src.step (encodeBody out) true).toOption
      (FileTrailer.restore bytes e parts next.bytes).toOption
    let compactFinal := finish compact == some actual
    let sharedFinal := finish shared == some actual
    let classRaw := (ClassView.setClassPath bytes path false none 4096 false).toOption
    let classLower := classRaw.bind fun out => ClassView.lowerExecHeaders bytes out 4096
    return s!"original={repr (baseAt e)} prepared={repr (baseAt prepared)} compactOffset={compact.header.phoff.val} sharedOffset={shared.header.phoff.val} compactMatches={compEq} sharedMatches={sharedEq} encoderMatches={normalEq} steppedMatches={stepped.bytes==actual} restoredMatches={restored==actual} finishedCompact={compactFinal} finishedShared={sharedFinal} classMatches={classRaw==some actual} loweredClassMatches={classLower==some actual}"
  else throw "no DYNAMIC"

def main (args : List String) : IO Unit := do
  for label in args do
    let bytes ← IO.FS.readBinFile (System.FilePath.mk label / "source")
    let actual ← IO.FS.readBinFile (System.FilePath.mk label / "after")
    match check bytes actual with
    | .ok result => IO.println s!"{(System.FilePath.mk label).fileName.getD label} {result}"
    | .error err => throw (IO.userError err)
