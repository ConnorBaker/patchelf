import Patchelf.Elf.SourceInsertion.ConstructedPath
open Patchelf Elf ClassView PoolAppend.Direct
def main (args : List String) : IO Unit := do
  let [file,mode] := args | throw (IO.userError "input mode")
  let src := (← IO.FS.readBinFile file).set! 7 3
  let tag := if mode=="force" then 15 else 29
  let text := "$ORIGIN/libs".toUTF8
  let display {α} : Except String α → String := fun x => match x with | .ok _ => "ok" | .error e => e
  IO.println (display (prepare src text tag 4096),display (checked src text tag 4096))
