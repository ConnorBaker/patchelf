import Patchelf.Elf.ClassCacheNotes
open Patchelf Elf ClassView

def layersAt (bytes : ByteArray) (page : Nat) : Except String (List LoadPages) := do
  let v ← view bytes
  let ws ← phtWorlds v (fun i => v.format.field bytes v.format.program (v.phBase i)) .both
  let some (_,ls,_) := ws.find? (fun w => w.1 == page) | throw "unregistered page size"
  return ls

def byteAt (src : ByteArray) (ls : List LoadPages) (va : Nat) : Option UInt8 := do
  let off ← (initialOffset ls src.size va).toOption
  return (off.bind (src[·]?)).getD 0

def top (ls : List LoadPages) := ls.foldl (fun n l => max n (max (l.fileVA.pos + l.fileVA.len)
  (l.zeroVA.pos+l.zeroVA.len))) 0

def main (args : List String) : IO Unit := do
  let page := args[0]!.toNat!
  let source := args[1]!
  let src ← IO.FS.readBinFile source
  let al ← IO.ofExcept (layersAt src page)
  for stage in args.drop 2 do
    let out ← IO.FS.readBinFile (source++"."++stage)
    let bl ← IO.ofExcept (layersAt out page)
    let mut delta := ByteArray.empty
    for va in [:max (top al) (top bl)] do
      let a := byteAt src al va
      let b := byteAt out bl va
      let tag := match a,b with
        | some x,some y => if x==y then 0 else 1
        | none,some _ => 2
        | some _,none => 3
        | none,none => 0
      delta := delta.push tag
    IO.FS.writeBinFile (source++"."++stage++"."++toString page++".delta") delta
