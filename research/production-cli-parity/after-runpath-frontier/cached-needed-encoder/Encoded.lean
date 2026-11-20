import EncodeCache
open Patchelf.Elf Patchelf.Research.NeededPublic.CacheProjection
local instance : DecidableEq StoredNeeded.Auxiliary := inferInstanceAs (DecidableEq (Nat × Nat × Nat × StoredNeeded.Names))
local instance : DecidableEq StoredNeeded.VersionRequirements := inferInstanceAs (DecidableEq (List (Nat × List StoredNeeded.Auxiliary)))

def main (args : List String) : IO Unit := do
  if let ["--same-parsed",a,b] := args then
    let p ← IO.ofExcept ((parse (← IO.FS.readBinFile a)).mapError reprStr)
    let q ← IO.ofExcept ((parse (← IO.FS.readBinFile b)).mapError reprStr)
    unless p.elf = q.elf do throw <| IO.userError "different projected inputs"
    IO.println "all parsed input fields equal"
    return
  let [input,output] := args | throw <| IO.userError "in out"
  let src ← IO.FS.readBinFile input
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some i := pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8 | throw <| IO.userError "cache"
  let some n := pe.elf.sections[i]? | throw <| IO.userError "no note"
  let parts := FileTrailer.split src pe.elf
  let before ← IO.ofExcept (StoredNeeded.interpret parts.body)
  let ⟨dropped, _⟩ ← IO.ofExcept (realize pe i n)
  let obs ← IO.ofExcept (StoredNeeded.interpret dropped)
  let options := [("libalpha.so".toUTF8,"alpha.so".toUTF8)]
  let some req ← IO.ofExcept (NeededReplacement.request parts.body pe.elf options) | throw <| IO.userError "request"
  let target ← IO.ofExcept ((parse dropped).mapError reprStr)
  let out ← IO.ofExcept (req.apply dropped target.elf none)
  let file ← IO.ofExcept (FileTrailer.restore src pe.elf parts out)
  let old := ResolutionCache.remove src pe.elf
  let sparse := old.toOption
  let finalObs ← IO.ofExcept (StoredNeeded.interpret file)
  unless before = obs && decide (finalObs = req.wanted) do throw <| IO.userError "elected names/aux differ"
  let note := file.extract n.offset.val (n.offset.val + n.encodedSize)
  let holes := parts.holes.filter (FileTrailer.hasData src)
  let preserved := holes.all fun h => src.extract h.start h.stop == file.extract h.start h.stop
  let reconstructed := holes.filter fun h => src.extract h.start h.stop != out.extract h.start h.stop
  let tail := src.extract parts.body.size src.size
  unless preserved && file.extract (file.size - tail.size) file.size == tail do
    throw <| IO.userError "original hole or true trailer changed"
  IO.println s!"data holes={holes.size} restored={reconstructed.size} trailing bytes={tail.size}"
  IO.println s!"bytes src={src.size} sparse={sparse.map (·.size)} encode={dropped.size} published={file.size} validOutput={(validateBytes file).isOk} sparseEqEncode={sparse.any (· == dropped)} electedOriginalAndFinal=true noteWindow={note.size} zeros={note.data.all (· == 0)}"
  IO.FS.writeBinFile output file
