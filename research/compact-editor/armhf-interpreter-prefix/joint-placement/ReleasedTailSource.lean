import ElfTheory.FirstPathPublication
import ElfTheory.PairExtent

open ElfTheory ElfTheory.FirstPath Editor.Header
def certified (src path requested : ByteArray) (fixed : List Area) : Option (Nat × ByteArray) := do
  let (o,pool) ← FirstPath.original? src path
  let tail ← terminal o.root.sections pool
  let (n,k) ← ElfPairExtent.padding? src o [] pool.file.len (path.size+1)
  let lead := ByteArray.mk (Array.replicate n 0)
  guard (requested.size < tail.file.len)
  let dest ← (List.range (tail.file.len-requested.size)).findSome? fun off =>
    let pos := tail.file.pos+off
    if preserves src fixed [(pos,requested.push 0)] then some pos else none
  (List.range o.root.programs.size).findSome? fun idx => do
    let width := pool.file.len+path.size+1+n+k
    let start ← ExtendedLoad.start? src o.root.programs idx pool.alignment width
    let loc ← ExtendedLoad.offer? src o.root.programs idx start width
    let load ← loc.programs.find? fun (ph : Entry) => ph.kind == 1 && ph.file.covers ⟨dest,requested.size+1⟩
    let v ← channel? o pool requested loc.programs dest (load.va+dest-load.file.pos) false lead k
    let size := liveSize (pool.file.len+path.size+1) (some v)
    let layout ← ExtendedLoad.offer? src o.root.programs idx start size
    let p ← bindAs? (some v) src path o pool layout []
    guard (p.permitted fixed && p.certificate?.isSome)
    return (dest,p.output)

def main (args : List String) : IO Unit := do
  let [input,path,requested,fixed,output] := args | throw (IO.userError "arguments")
  let src ← IO.FS.readBinFile input
  let holds := fixed.toNat?.toList.map (fun n => Area.mk n 1)
  let some (pos,out) := certified src path.toUTF8 requested.toUTF8 holds | throw (IO.userError "source insufficient")
  IO.println pos
  IO.FS.writeBinFile output out
