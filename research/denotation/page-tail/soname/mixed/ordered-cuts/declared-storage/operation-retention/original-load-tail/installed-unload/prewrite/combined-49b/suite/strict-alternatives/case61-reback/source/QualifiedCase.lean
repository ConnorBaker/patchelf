import Resource
import Case
open Reback Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    for raw in ["/x","/new-and-long"] do
      let g ← IO.ofExcept (fromSource b raw.toUTF8 pure)
      let out ← IO.ofExcept (rebackPath b raw.toUTF8 false)
      let got := qualify b raw.toUTF8 false ⟨4096,4096⟩ [.linuxMain,.glibcOpened]
      let accepted := got.isOk
      let spent ← IO.ofExcept (linkedBytes out)
      let pool := livePool g b raw.toUTF8
      let copies := spent == pool
      let old := out.extract (g.pool.file.pos+g.index) (g.pool.file.pos+g.index+g.old.size+1)
      let controls ← [.linuxMain,ProgramTableUse.glibcOpened].mapM fun mode => IO.ofExcept (actualRead b out g mode)
      let diffs := controls.map (·.1)
      let incoming := g.pool.file.bytes b
      let duplicate := (List.range incoming.size).countP fun i => incoming.extract i (i+g.old.size+1)==g.old.push 0
      IO.println s!"{file} {raw} certified {accepted} partition {repr diffs} oldErased {old.data.all (· == 0)} freshLinkedPool {copies} originalOccurrences {duplicate}"
      unless accepted == !file.endsWith "pageAlias" && (diffs.all (· == 0)) == accepted && copies &&
          old.data.all (· == 0) do throw (IO.userError "counterexample mismatch")
