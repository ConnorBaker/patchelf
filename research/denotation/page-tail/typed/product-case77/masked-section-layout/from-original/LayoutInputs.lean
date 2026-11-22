import EncodingImage
import Image
import Patchelf.CLI.Flags
open Patchelf Elf Encoder ClassView MappedPathSet StoredNeeded I386Image CLI
namespace TypedPlaced
def layout (opts : Options) (e : ElfFile) (s : PathNameSource) (v : ValidElfFile) (raw : ByteArray) : ElfFile :=
  let edited := Adapter.toElfFile e (replacePathAt v true raw none)
  let page := s.worlds.foldl (fun p world => max p world.1) (opts.pageSize.getD 0)
  let mask := edited.sections.mapIdx fun i _ => some i == e.dynstrIdx
  let layout := prepLayoutForEncodeWith (some page) (syncDtStrszInFile edited) (some mask)
    (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true
  let ps := layout.phdrs
  let ps := if let some page := opts.pageSize then ps.mapIdx fun i ph =>
    if e.phdrs.size ≤ i && ph.type == Layout.PhType.PT_LOAD then
      {ph with align := ⟨growthAlignment (some page) e⟩} else ph
    else ps
  {layout with phdrs := ps}

def inputs (src : ByteArray) (e : ElfFile) (s : PathNameSource) : Except String FileTrailer.Input := do
  let parts := FileTrailer.split src e
  let tail : Span := ⟨parts.body.size,src.size-parts.body.size⟩
  let cells := (relativeReads tail (← objectProtectionAt src s (pure [tail]))).eraseDups
  let input := {parts with holes := parts.holes ++ (cells.map fun r => ⟨tail.pos+r.pos,tail.pos+r.pos+r.len⟩).toArray}
  return input

/-- The view and unmaterialized encoding both originate in the input typed ELF. -/
def body (src raw : ByteArray) (o : Options) (e : ElfFile) (s : PathNameSource)
    (old : pathNameSource src=.ok (some s)) (v : ValidElfFile) : Moved.Image src :=
  let tree := layout o e s v raw
  ⟨s,zeroBytes (encodedFileSize tree),encodeBody tree,ImageEncoding.assignments tree,old,ImageEncoding.render tree⟩
end TypedPlaced
