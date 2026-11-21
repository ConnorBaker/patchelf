import RoomCommand
open Patchelf Elf ClassView CLI I386Construction
/-- Discriminate first success, licensed retry and the untyped fallback on the same public command's stage. -/
def route : IO Unit := do
  for file in ["200-200-200","208-240-200","base.elf"] do
    let src ← IO.FS.readBinFile file
    let .ok h := header src 0 | throw <| IO.userError "header"
    let txt := "$ORIGIN/libs".toUTF8
    let v ← IO.ofExcept (view h.staged)
    let mid := v.pathRoom h.staged
    let first := PoolAppend.Direct.construct h.staged txt 29 4096
    let fallback := setClassPath h.staged txt false none 4096 false
    let out ← IO.ofExcept (directWithRoom h.staged txt 29 4096)
    let bytes ← IO.FS.readBinFile (file++".sysv")
    unless out==bytes do throw <| IO.userError "selection mismatch"
    let status := fun {α : Type} (x : Except String α) => match x with | .error e => e | .ok _ => "ok"
    IO.println (file,status first,status mid,(fallback.map (· == out)))
#eval route
