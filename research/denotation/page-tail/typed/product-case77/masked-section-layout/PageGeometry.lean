import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def main (args : List String) : IO Unit := do
  let [file,request,dir] := args | throw (IO.userError "file request directory")
  let src ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let tv ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
  let raw := request.toUTF8
  let edited := Adapter.toElfFile e (replacePathAt tv true raw (exclusivePath? src e tv none (some raw)))
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "path sources absent")
  let parts := FileTrailer.split src e
  let pool := some (edited.sections.mapIdx fun i _ => some i == e.dynstrIdx)
  let sync := fun target => syncDtAddrTagsInFile target (placedAddress e target)
  let record := fun (name : String) (r : Except String ByteArray) => do
    match r with
    | .error why => IO.println s!"{name}\t{why}"
    | .ok bs => IO.FS.writeBinFile (System.FilePath.mk dir / name) bs
  let emit := fun (name : String) (r : Except String ByteArray) => do
    record name r
    record (name++"-restore") (r >>= FileTrailer.restore src e parts >>= MappedPathSet.cleanup src roles)
    -- The fixture's last byte has an original loader observation at its original coordinate.
    -- This supplies the source fact to the preexisting restoration policy, without selecting any ELF geometry.
    let both := {parts with holes := parts.holes.push ⟨src.size-1,src.size⟩}
    record (name++"-observed") (r >>= FileTrailer.restore src e both >>= MappedPathSet.cleanup src roles)
    let trailer := {parts with holes := parts.holes.push ⟨parts.body.size,src.size⟩}
    record (name++"-trailer") (r >>= FileTrailer.restore src e trailer >>= MappedPathSet.cleanup src roles)
  let tail : Span := ⟨parts.body.size,src.size-parts.body.size⟩
  let some mainRoles ← IO.ofExcept (pathNameSourceFor .linuxMain src) | throw (IO.userError "missing main roles")
  let reads ← IO.ofExcept (MappedPathSet.objectProtectionAt src mainRoles (pure [tail]))
  let keep := (reads.filter (fun r => tail.overlaps r)).eraseDups
  IO.println s!"support_{keep.length}\t{keep.map (fun r => (r.pos,r.len))}"
  for page in [4096, 8192, 16384, 32768, 65536, 131072] do
    let out := prepLayoutForEncodeWith (some page) (syncDtStrszInFile edited) pool sync true
    let plan := {parts with holes := parts.holes ++ (keep.map fun r => ⟨r.pos,r.pos+r.len⟩).toArray}
    record ("page-"++toString page)
      (FileTrailer.restore src e plan (encodeBody out) >>= MappedPathSet.cleanup src roles)
  emit "typed" (encodePathEditWith {forceRpath := true} src e edited (some src))
  emit "reserved" ((reservePathTable none src e edited).map encodeBody)
  emit "prepared" ((preparePathTable none e edited).map encodeBody)
  for shared in [false,true] do
    let out := prepLayoutForEncodeWith none (syncDtStrszInFile edited) pool sync shared
    emit ("masked-"++toString shared) (.ok (encodeBody out))
    let out' := growEOFWithFreshPtLoadReloc none (syncDtStrszInFile edited) shared
    emit ("fresh-"++toString shared) (.ok (encodeBody (sync out')))
  emit "class" (setClassPath src raw true none 4096 false)
  emit "room" (directWithRoom src raw 15 4096)
  emit "raw" (MappedPathSet.moveRawPool src roles raw true)
