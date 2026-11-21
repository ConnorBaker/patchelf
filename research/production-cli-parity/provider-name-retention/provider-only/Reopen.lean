import Patchelf.Main
open Patchelf Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def witness (src out : ByteArray) (pairs : List Names) : Except String Unit := do
  let before ← (← view src).stringRoles src pathStringTag
  let after ← (← view out).stringRoles out pathStringTag
  need (after == before.map (Array.map fun (tag,n) => (tag,if tag == 1 then rename pairs n else n))) "nine"
  let (owners,vs) ← interpret src
  checkObservation true (owners.map (action pairs),vs) out
  checkElected (← elect src) out pairs
  retainForeignOperands src out
  retainRuntimeRelocations src out
  need (roleNotesCacheFree (← roleNotes src)) "cache"
def retag (b : ByteArray) (k : String) : ByteArray := Id.run do
  let mut b := b
  if k == "pathless" || k == "pathless-split" then
    for i in [0x3f5c,0x6f5c] do b := b.set! i 24
  if k == "pathless-split" then
    b := b.set! 0x6fdc 0xfa
    b := b.set! 0x6fdd 0xfe
    b := b.set! 0x6fde 0xff
    b := b.set! 0x6fdf 0x6f
    b := b.set! 0x6fe0 31
  if k == "duplicate" then
    for i in [0x3fcc,0x6fdc] do
      b := b.set! i 29
      b := b.set! (i+4) 21
  if k == "samepool" || k == "onesite" then
    b := b.set! (52+4*32+5) 0x18
    if k=="onesite" then b := b.set! (52+8*32+5) 0x3f
    for i in [0x29:0x40] do b:=b.set! (0x1000+i) b[0x5000+i]!
    for i in [0x50:0x800] do b:=b.set! (0x1000+i) b[0x5000+i]!
  return b
#eval show IO Unit from do
  let original ← IO.FS.readBinFile "original"
  let pairs := [("libchoice.so".toUTF8,"foo.so".toUTF8)]
  for k in ["base","pathless","duplicate","samepool","onesite","pathless-split"] do
    let src := retag original k
    let filename := k++".src"
    let dest := k++".normal"
    IO.FS.writeBinFile filename src
    IO.FS.writeBinFile dest "sentinel".toUTF8
    let rc ← _root_.main ["--replace-needed","libchoice.so","foo.so","--output",dest,filename]
    let after ← IO.FS.readBinFile dest
    let alternative := do
      let some s ← elect src | throw "missing source roles"
      discard <| providerChoicesFor src none pairs s true
    IO.println s!"{k}: normal={rc}, sentinel={after == "sentinel".toUTF8}, proposal={repr alternative}, witness={repr (witness src after pairs)}"
