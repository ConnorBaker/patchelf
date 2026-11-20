import Patchelf.Elf.MappedRequirements

open Patchelf.Elf.MappedRequirements

def main (args : List String) : IO Unit := do
  let [original, once, twice] := args | throw (IO.userError "expected original, once, twice")
  let read := fun (file : String) => do
    let some s ← IO.ofExcept (elect (← IO.FS.readBinFile file)) | throw (IO.userError "missing i386 roles")
    pure s
  let s ← read original
  let t ← read once
  let u ← read twice
  let a := "libchoice.so".toUTF8
  let b := "other.so".toUTF8
  let pairs := [(a,b),(b,a)]
  IO.println (s.meaning pairs == t.meaning [])
  IO.println (t.meaning pairs == u.meaning [])
  IO.println (s.meaning [] == u.meaning [])
