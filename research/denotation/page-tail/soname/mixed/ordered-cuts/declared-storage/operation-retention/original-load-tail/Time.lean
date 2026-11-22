import Overlay
open Patchelf.Elf Patchelf.Elf.ClassView LoadTail

def main (args : List String) : IO Unit := do
  let kind :: files := args | throw (IO.userError "kind source...")
  for file in files do
    let input ← IO.mkRef (← IO.FS.readBinFile file)
    let result ← IO.mkRef false
    let t ← IO.monoNanosNow
    for _ in [:100] do
      let b ← input.get
      let ok ← IO.ofExcept <| do
        let spans ← if kind == "overlay" then overlay b 4096 false else pure (intervals (← view b) b)
        let a ← observe b spans .linuxMain 4096
        let c ← observe b spans .glibcOpened 4096
        return a.length == spans.length && c.length == spans.length
      result.set ok
    let elapsed ← IO.monoNanosNow
    IO.println s!"{kind} {file} {← result.get} {(elapsed-t)/100}"
