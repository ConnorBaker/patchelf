import WatchChoice
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded

def scrubWords (current : ByteArray) (reads : List Span) (occurrences : List (ByteArray × Span)) : Except String Words := do
  let mut words := []
  for (old,area) in occurrences do
    let mut start := none
    for i in [:old.size+1] do
      let pos := area.pos+i
      let clear := i < old.size && pos < current.size && current[pos]? == old[i]? &&
        !reads.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)
      if clear then start := some (start.getD pos)
      else if let some lo := start then
        let span := Span.mk lo (pos-lo)
        let bytes := rewritePathRange (span.bytes current) 0 span.len
          (ByteArray.mk (Array.replicate (span.len+1) 0))
        words := (span,bytes)::words
        start := none
  return words
end Patchelf.Elf.ClassView.MappedPathSet
