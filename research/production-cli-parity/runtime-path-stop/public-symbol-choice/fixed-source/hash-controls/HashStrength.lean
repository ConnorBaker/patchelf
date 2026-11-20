import HashSource

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded MappedVersym

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    let r ← IO.ofExcept (RuntimePathStop.read src)
    let ws := r.words src
    let (_,layers,origins) :: _ ← IO.ofExcept (phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both)
      | throw (IO.userError "missing worlds")
    let some origin := origins[0]? | throw (IO.userError "no PHT")
    let (_,rows) ← IO.ofExcept (v.mappedDynamic src layers origin)
    let addr ← IO.ofExcept (dynamicValue rows 0x6ffffef5 "multiple" "missing")
    let area ← IO.ofExcept (v.runtimeOrigin (some layers) src (addr+12) 1)
    let next := (src[area.pos]?.getD 0) ^^^ 1
    let planned := (area,ByteArray.mk #[next]) :: ws
    let read := fun bs => gnuLookup v.format (v.runtimeBytes (some layers) bs) addr (src.size/v.format.symbol.size) v.format.word
    let left ← IO.ofExcept (read src)
    let right ← IO.ofExcept (read (emit src planned))
    IO.println s!"{System.FilePath.fileName path} count={left.1}/{right.1} full={left==right} admission={(stableGNU v src planned layers addr (src.size/v.format.symbol.size) v.format.word).isOk}"
