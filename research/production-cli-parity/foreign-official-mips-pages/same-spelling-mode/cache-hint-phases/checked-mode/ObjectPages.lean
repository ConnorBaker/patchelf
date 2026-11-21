import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf ClassView
def observe (src : ByteArray) : Except String (List (Nat × List (Option Nat × ByteArray))) := do
  let v ← view src
  let sec ← v.section src ".note.ABI-tag"
  let ws ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  return ws.map fun (p,ls,_) => (p,[0x4001fc,sec.addr].map fun addr =>
    let orig := pageOrigin ls ⟨addr,32⟩
    (orig,orig.elim {} fun n => src.extract n (n+32)))
def main (files : List String) : IO Unit := do
  for f in files do IO.println (System.FilePath.fileName f,repr (observe (← IO.FS.readBinFile f)))
