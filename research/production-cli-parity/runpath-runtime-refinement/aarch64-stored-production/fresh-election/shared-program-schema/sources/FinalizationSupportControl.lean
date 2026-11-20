import Patchelf.CLI
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
 def main (args : List String) : IO Unit := do
  let [input,publicOutput,mutant,text] := args | throw (IO.userError "INPUT PUBLIC MUTANT TEXT")
  let src ← IO.FS.readBinFile input
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let before := parsed.elf
  let typed ← IO.ofExcept ((Adapter.ofElfFile before).mapError reprStr)
  let ⟨present⟩ ← IO.ofExcept (if h : typed.dynamic.isSome then .ok (PLift.up h) else .error "no dynamic")
  let edited := Adapter.toElfFile before (replacePathBytes src before typed false text.toUTF8 present none)
  let placed := (PoolGrowth.extend? before edited).getD edited
  let normalized := prepLayoutForEncodeWith none (syncDtStrszInFile placed) (lostMappings before placed)
    (fun target => syncDtAddrTagsInFile target (placedAddress before target))
  let good := encodeBody normalized
  let published ← IO.FS.readBinFile publicOutput
  let parts := FileTrailer.split src before
  let restored ← IO.ofExcept (FileTrailer.restore src before parts good)
  IO.println s!"encodedBody={good.size} published={published.size} sourceBody={parts.body.size} prefixMatches={published.extract 0 good.size == good} trailerRestoreMatches={restored == published}"
  unless restored == published do throw (IO.userError "different actual finalization")
  IO.FS.writeBinFile mutant good
  for r in parts.holes do
    if FileTrailer.hasData src r then IO.println s!"nonzeroHole=[{r.start},{r.stop})"
  let differences := (List.range good.size).filter (fun i => good[i]! != published[i]!)
  IO.println s!"interiorDifferenceCount={differences.length} positions={differences}"
  let rawView ← IO.ofExcept (view good)
  let finalView ← IO.ofExcept (view published)
  unless rawView.segments == finalView.segments do throw (IO.userError "final PHT changed")
  unless good.extract 0 64 == published.extract 0 64 do throw (IO.userError "final header changed")
  IO.println s!"actualFinalHeaderSame=true actualFinalPHTSame=true actualSegments={finalView.segments.size}"
