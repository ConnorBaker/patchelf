import Names
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  for arg in args do
    let bs ← IO.FS.readBinFile arg
    let v ← IO.ofExcept (view bs)
    let count := fun (r : Except String (List Nat)) => r.map List.length
    let req := "/packages/relocated/toolchain/lib/ld.so.1".toUTF8
    let grow := fun keep => (growInterpreter v bs req 4096 keep).map fun out => out.size
    IO.println s!"{System.FilePath.fileName arg} kernel={repr ((v.kernelInterpreter bs).map String.fromUTF8!)} section={repr ((v.interpreter bs).map String.fromUTF8!)} origin={repr (count (interpreterWorlds v bs))} name={repr (count (nameWorlds v bs))} grow={repr (grow false)} keep={repr (grow true)}"
