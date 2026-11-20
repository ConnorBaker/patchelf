import Patchelf.Elf.PrintedRunpath
open Patchelf.Elf.ClassView
def main : IO Unit := do
  for wide in [false,true] do
    for msb in [false,true] do
      let f : Format := ⟨wide,msb⟩
      let stride := f.dynamic.size
      let raw := ByteArray.mk (Array.replicate (3*stride) 0)
      let .ok raw := f.put raw f.dynamic 0 .tag 29 | throw (IO.userError "tag")
      let .ok raw := f.put raw f.dynamic 0 .value 7 | throw (IO.userError "value")
      for len in [2*stride-1,2*stride,2*stride+1,3*stride-1,3*stride,3*stride+1] do
        let actual := PrintPath.runtimeRows raw f ⟨0,len⟩
        let expected : Except String (List (Nat × Nat)) :=
          if len > raw.size then .error "invalid dynamic extent"
          else if len < 2*stride then .error "unterminated DYNAMIC" else .ok [(29,7)]
        unless reprStr actual == reprStr expected do throw (IO.userError (reprStr actual))
        IO.println (wide,msb,len,reprStr actual)
