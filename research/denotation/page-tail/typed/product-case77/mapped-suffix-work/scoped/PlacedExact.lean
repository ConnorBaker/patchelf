import Patchelf.CLI.Flags
import ScopedBinding
namespace Patchelf.CLI
open Patchelf.Elf
open ClassView MappedPathSet in
def incumbentPlaced (opts : Options) (src : ByteArray) (e : ElfFile) (s : PathNameSource)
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

theorem placed_exact (opts src elf s raw) :
    placedPathPool opts src elf s raw = incumbentPlaced opts src elf s raw := by
  unfold placedPathPool incumbentPlaced
  rw [protection_exact]
  rfl
end Patchelf.CLI
