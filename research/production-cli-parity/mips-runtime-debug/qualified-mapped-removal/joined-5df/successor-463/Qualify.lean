import Certify

open Patchelf.Elf.ClassView.MipsRemoval

def observeCertificate (input output : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile input
  let a ← IO.ofExcept (admit src)
  IO.println (repr (a.worlds.length,(a.worlds.map (fun w => w.2.2.length)).sum,a.p.words.length))
  let c ← IO.ofExcept (certified src)
  IO.FS.writeBinFile output c.bytes
