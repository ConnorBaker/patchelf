import ModeCapture
open Patchelf Elf ClassView
private def observe (b : ByteArray) := (do
  let v ← view b
  let worlds ← phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
  let roles ← worlds.mapM fun (page,layers,origins) => do
    let rows ← origins.mapM fun origin => do
      let (_,rs) ← v.mappedDynamic b layers origin
      return (origin,rs,(← v.mappedPool b layers rs).2)
    let image := layers.map fun l => (l.fileVA,l.fileBase,l.zeroVA,l.readable,l.hasFile)
    return (page,image,rows)
  return (v,roles) : Except String _)
#eval show IO Unit from do
  let b ← IO.FS.readBinFile (← IO.getEnv "MIPS_SHADOW").get!
  let v ← IO.ofExcept (view b)
  let original ← IO.ofExcept (observe b)
  let [(page,_,roles)] := original.2 | throw <| IO.userError "expected one page world"
  let some (origin,_,_) := roles[0]? | throw <| IO.userError "missing role"
  let p := v.format.program.locate .physicalAddress origin
  let updated := b.set! p.pos (b[p.pos]! ^^^ 1)
  let current ← IO.ofExcept (observe updated)
  let area : Span := ⟨origin,v.pht.len⟩
  IO.println (page,origin,p.pos,area.bytes b == area.bytes updated,original == current)
