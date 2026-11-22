import Patchelf.Elf.PackageObjectReads
open Patchelf.Elf.ClassView

private def origins (b : ByteArray) : Except String (List (Nat × List Nat)) := do
  let v ← view b
  let worlds ← activeWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
  return worlds.map fun w => (w.1, w.2.map Prod.snd)

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected two package files")
  let src ← IO.FS.readBinFile a
  let dst ← IO.FS.readBinFile b
  let old ← IO.ofExcept (origins src)
  let new ← IO.ofExcept (origins dst)
  let pages := [65536,32768,16384,8192,4096]
  unless old == pages.map (fun p => (p,[64,64])) &&
         new == pages.map (fun p => (p,[8192,8192])) do
    throw (IO.userError s!"unexpected program table origins {repr old} {repr new}")
  let ids := [(25,47),(25,50)]
  let before ← IO.ofExcept (packageObjectReads src ids)
  let after ← IO.ofExcept (packageObjectReads dst ids)
  unless before.meaning src == after.meaning dst do
    throw (IO.userError "program table placement changed the registered reading")
  IO.println "Both declared objects agree in all ten loader readings."
