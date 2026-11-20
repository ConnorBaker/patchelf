import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [input,req,dest] := args | throw (IO.userError "input request destination")
  let src ← IO.FS.readBinFile input
  let txt ← IO.FS.readBinFile req
  let e ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let parts := FileTrailer.split src e.elf
  let r ← IO.ofExcept ((replacePathRowsBytes {} src e.elf txt).mapError (fun x => reprStr x))
  let .bytes raw := r | throw (IO.userError "expected bytes")
  IO.FS.writeBinFile dest raw
  IO.println s!"parsed path rows={(e.elf.dynamic.getD #[]).countP (·.isRpathish)} full={src.size} body={parts.body.size} replaced={raw.size} cache-free={((ResolutionCache.cacheOwner src e.elf).toOption == some none)}"
