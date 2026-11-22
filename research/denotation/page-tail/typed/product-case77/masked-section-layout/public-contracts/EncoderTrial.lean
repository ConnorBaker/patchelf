import Patchelf.CLI.Flags
open Patchelf Elf CLI
open ClassView MappedPathSet in
def usingEncoder (complete : Bool) (opts : Options) (src : ByteArray) (e : ElfFile) (s : PathNameSource)
    (raw : ByteArray) : Except String ByteArray := do
  let v ← (Adapter.ofElfFile e).mapError reprStr
  let edited := Adapter.toElfFile e (replacePathAt v true raw none)
  let parts := FileTrailer.split src e
  let tail : Span := ⟨parts.body.size,src.size-parts.body.size⟩
  let cells := (relativeReads tail (← objectProtectionAt src s (pure [tail]))).eraseDups
  let input := {parts with holes := parts.holes ++ (cells.map fun r => ⟨tail.pos+r.pos,tail.pos+r.pos+r.len⟩).toArray}
  let page := s.worlds.foldl (fun p world => max p world.1) (opts.pageSize.getD 0)
  let mask := edited.sections.mapIdx fun i _ => some i == e.dynstrIdx
  let body := if complete then encodeEditWith (some page) e edited (some src) else
    encodeWithTable (some page) edited (some mask)
      (fun t => syncDtAddrTagsInFile t (placedAddress e t))
  let out ← FileTrailer.restore src e input body
  need ((← ownedSectionSymbols src) == (← ownedSectionSymbols out)) "changed section symbol"
  return out

def alternative (complete : Bool) (opts : Options) (input : ByteArray) (e : ElfFile) (raw : ByteArray) : Except String ByteArray := do
  let place := fun src elf => moveOrdinaryPoolUsing src elf raw (fun s => usingEncoder complete opts src elf s raw) true
  if (e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone then return ← place input e
  let _ ← (validateImageSections input e).mapError (·.message)
  let some (_,none) ← ResolutionCache.cacheOwner input e | throw "separate placement requires a named-only cache"
  let (clean,_,frame) ← ResolutionCache.prepareEdit input e
  let pe ← (parse clean).mapError parseErrorMessage
  let out ← place clean pe.elf
  ClassView.need (keepsPathSuffix input e out)
    "separate placement changes original file trailer"
  if let some notes := frame then notes.check out
  let some src ← ClassView.pathNameSource input | throw "missing original path roles"
  ClassView.MappedPathSet.check input src raw true out


def main (args : List String) : IO Unit := do
  let [file,operand,pageArg,folder] := args | throw (IO.userError "SOURCE REQUEST PAGE OUTPUT_DIR")
  let src ← IO.FS.readBinFile file
  let raw := operand.toUTF8
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let page := pageArg.toNat?
  let opts : Options := {forceRpath:=true,pageSize:=page}
  let .files a ← parseFlagArgs ["--force-rpath","--set-rpath",operand,"--output",folder++"/issued",file] {}
    | throw (IO.userError "path arguments")
  for (name,result) in [("selected",separateOrdinaryPool opts src pe.elf raw),
      ("table",alternative false opts src pe.elf raw),("edit",alternative true opts src pe.elf raw)] do
    match result >>= pathOrNeededBytes a opts src with
    | .error err => IO.println s!"{name} error {err}"
    | .ok pair =>
      IO.FS.writeBinFile (System.FilePath.mk folder / name) pair.1
      IO.println s!"{name} ok {pair.1.size} valid={(validateBytes pair.1).isOk}"
