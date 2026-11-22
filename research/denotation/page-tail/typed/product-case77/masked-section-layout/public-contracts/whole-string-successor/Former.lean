import Patchelf.CLI.Flags
namespace Patchelf.CLI.BeforePool
open Patchelf.Elf
def moveOrdinaryPoolUsing (input : ByteArray) (e : ElfFile) (raw : ByteArray)
    (place : ClassView.PathNameSource → Except String ByteArray) (growing := false) : Except String ByteArray := do
  ClassView.need ((ResolutionCache.cacheOwner input e).toOption == some none)
    "pool move requires source cache absence"
  ClassView.need (e.header.machine == 183) "unsupported pool-move source"
  let _ ← (validateImageSections input e).mapError (·.message)
  let some source ← ClassView.pathNameSource input | throw "missing source path roles"
  ClassView.need (ClassView.MappedPathSet.supported source true) "unsupported moved-pool cleanup source"
  let out ← place source
  let some target ← ClassView.pathNameSource out | throw "missing moved path roles"
  ClassView.need (ClassView.MappedPathSet.supported target true) "unsupported moved-pool cleanup target"
  let out ← ClassView.MappedPathSet.cleanup input source out (moved := true)
  let out ← ClassView.MappedPathSet.check input source raw true out
  ClassView.need ((growing || out.size == input.size) && keepsPathSuffix input e out)
    "pool move changes file trailer"
  let pe ← (parse out).mapError (fun err => (ValidateFailure.parseFailed err).message)
  let _ ← (validateImageSections out pe.elf).mapError (·.message)
  ClassView.need ((ResolutionCache.cacheOwner out pe.elf).toOption == some none)
    "pool move requires emitted cache absence"
  return out

open ClassView MappedPathSet in
def placedPathPool (opts : Options) (src : ByteArray) (e : ElfFile) (s : PathNameSource)
    (raw : ByteArray) : Except String ByteArray := do
  let v ← (Adapter.ofElfFile e).mapError reprStr
  let edited := Adapter.toElfFile e (replacePathAt v true raw none)
  let parts := FileTrailer.split src e
  let tail : Span := ⟨parts.body.size,src.size-parts.body.size⟩
  let cells := (relativeReads tail (← objectProtectionAt src s (pure [tail]))).eraseDups
  let input := {parts with holes := parts.holes ++ (cells.map fun r => ⟨tail.pos+r.pos,tail.pos+r.pos+r.len⟩).toArray}
  let page := s.worlds.foldl (fun p world => max p world.1) (opts.pageSize.getD 0)
  let mask := edited.sections.mapIdx fun i _ => some i == e.dynstrIdx
  let layout := prepLayoutForEncodeWith (some page) (syncDtStrszInFile edited) (some mask)
    (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true
  let ps := layout.phdrs
  let ps := if let some page := opts.pageSize then ps.mapIdx fun i ph =>
    if e.phdrs.size ≤ i && ph.type == Layout.PhType.PT_LOAD then
      {ph with align := ⟨growthAlignment (some page) e⟩} else ph
    else ps
  let out ← FileTrailer.restore src e input (encodeBody {layout with phdrs := ps})
  need ((← ownedSectionSymbols src) == (← ownedSectionSymbols out)) "changed section symbol"
  return out

/-- A named cache is erased with its typed section-index transport before placing
the grown string table. Recheck the completed edit against the original observations. -/
def separateOrdinaryPool (opts : Options) (input : ByteArray) (e : ElfFile) (raw : ByteArray) : Except String ByteArray := do
  let place := fun src elf => moveOrdinaryPoolUsing src elf raw (fun s => placedPathPool opts src elf s raw) true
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


end Patchelf.CLI.BeforePool
