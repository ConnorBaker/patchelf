import Overlay
open Patchelf.Elf Patchelf.Elf.ClassView LoadTail

def main (args : List String) : IO Unit := do
  let src :: outputs := args | throw (IO.userError "source outputs")
  let b ← IO.FS.readBinFile src
  for h in [false,true] do
    let spans ← IO.ofExcept (overlay b 4096 h)
    IO.println s!"holes={h} ranges={spans.map fun s => (s.pos,s.len)}"
    for dst in outputs do
      let out ← IO.FS.readBinFile dst
      for (name,mode) in [("exec",ProgramTableUse.linuxMain),("open",.glibcOpened)] do
        let result := do return (← observe b spans mode 4096) == (← observe out spans mode 4096)
        IO.println s!"{dst} {name} {repr result}"
