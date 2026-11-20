import Patchelf.Elf.ResolutionCache
open Patchelf.Elf
open ResolutionCache

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw <| IO.userError "input output"
  let src ← IO.FS.readBinFile input
  let .ok pe := parse src | throw <| IO.userError "source parse failed"
  let .ok plan := stableRemoval src pe.elf | throw <| IO.userError "source qualification refused"
  let out := StoredNeeded.emit src plan.val.words
  let .ok target := ClassView.view out | throw <| IO.userError "target view failed"
  let .ok [] := target.runtimeCacheNotes out | throw <| IO.userError "target cache still visible"
  let .ok parsed := parse out | throw <| IO.userError "target parse failed"
  unless pe.elf.phdrs.size == parsed.elf.phdrs.size && pe.elf.sections.size == parsed.elf.sections.size do
    throw <| IO.userError "changed table counts"
  let .ok before := ClassView.retainedNotes src | throw <| IO.userError "source NOTE read failed"
  let .ok after := ClassView.retainedNotes out | throw <| IO.userError "target NOTE read failed"
  unless before == after do
    throw <| IO.userError "changed other NOTE meanings"
  IO.FS.writeBinFile output out
  IO.println s!"qualified, cache absent, other NOTE meanings/counts retained, {src.size}→{out.size}"
