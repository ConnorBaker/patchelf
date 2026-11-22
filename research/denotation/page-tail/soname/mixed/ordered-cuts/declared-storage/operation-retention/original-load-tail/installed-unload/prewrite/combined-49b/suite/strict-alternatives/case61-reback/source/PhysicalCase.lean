import Actual
open Reback Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for raw in ["/x".toUTF8,"/new-and-long".toUTF8] do
      let g ← IO.ofExcept (fromSource src raw pure)
      let lo := afterStop g; let hi := throughProgram g
      let requests := [(lo,hi,"original"),(g.dyn.file.pos,hi,"including active dynamic")]
      for (a,b,name) in requests do
        let expected := rights g src raw false a b
        IO.println s!"{name} {a}..{b}: {repr expected}"
        if name == "original" then
          IO.ofExcept expected
          let out ← IO.ofExcept (rebackPath src raw false)
          unless src.extract a b == out.extract (a+g.shift) (b+g.shift) do throw (IO.userError "changed copy")
          unless (livePool g src raw) == out.extract (src.size+g.shift) out.size do throw (IO.userError "changed live pool")
          unless out.extract (g.pool.file.pos+g.index) (g.pool.file.pos+g.index+g.old.size+1) == blank (g.old.size+1) do throw (IO.userError "changed erasure")
        else if expected.isOk then throw (IO.userError "active dynamic erroneously licensed")
