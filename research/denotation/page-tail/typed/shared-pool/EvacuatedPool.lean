module
public import Patchelf.Elf.MappedPathSet
public import Patchelf.Elf.FileTrailer
public import Patchelf.Elf.ResolutionCacheIO
public import Patchelf.Elf.Validate
@[expose] public section
open Patchelf.Elf ClassView MappedPathSet
namespace TailPlacement

/-- Evacuate a final, non-allocated SHT and reattach the original EOF trailer.
The old absolute trailer stays in place; the old SHT has become a granted zero window. -/
def evacuate (src : ByteArray) (v : View) (body : Nat) : Except String ByteArray := do
  let tbl := v.sht
  need (tbl.within src.size && tbl.pos+tbl.len==body && v.exclusive tbl &&
    ![v.ehdr,v.pht].any (·.overlaps tbl) && !v.segments.any (fun s => s.file.overlaps tbl))
    "no final independent section table"
  let start := Layout.roundUp src.size v.format.word
  let hdr ← v.format.put src v.format.header 0 .shoff start
  let zeros := fun n => ByteArray.mk (Array.replicate n 0)
  let tail := src.extract body src.size
  let headBytes := hdr.extract 0 tbl.pos ++ zeros tbl.len
  return (headBytes ++ tail) ++ (zeros (start-src.size) ++ tbl.bytes src) ++ tail

/-- Compare the complete caller's freshly elected trailer as well as the former
absolute byte extent. The same underlying pool realization serves both paths. -/
def vacated (src raw : ByteArray) : Except String ByteArray := do
  let some s ← pathNameSource src | throw "missing original path roles"
  let parsed ← (parse src).mapError reprStr
  let body := (FileTrailer.split src parsed.elf).body.size
  let roles := fun (b : ByteArray) (e : ElfFile) => (ResolutionCache.cacheOwner b e).toOption == some none
  need (roles src parsed.elf && (validateImageSections src parsed.elf).isOk && supported s true)
    "unsupported ordinary source or cache"
  let tail := Span.mk body (src.size-body)
  let reads ← objectProtectionAt src s (.ok [tail])
  for i in [body:src.size] do
    need (src[i]! == 0 || reads.any (·.overlaps ⟨i,1⟩)) "opaque nonzero input trailer"
  let relocated ← evacuate src s.view body
  let some mid ← pathNameSource relocated | throw "missing relocated path roles"
  let out ← moveRawPoolUsing relocated mid raw true (some s.view.sht)
  let clean ← cleanup src s out (moved:=true)
  let result ← check src s raw true clean
  let target ← (parse result).mapError reprStr
  need (roles result target.elf && (validateImageSections result target.elf).isOk)
    "unsupported ordinary result or cache"
  let endPos := (FileTrailer.split result target.elf).body.size
  let tail := src.extract body src.size
  need (result.extract body src.size == tail && result.extract endPos result.size == tail)
    "absolute or freshly elected EOF trailer changed"
  return result

end TailPlacement
