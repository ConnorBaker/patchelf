import ModeCapture
open Patchelf Elf ClassView
private def probe (b : ByteArray) := (do
  let v ← view b
  let worlds ← phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
  worlds.mapM fun (page,layers,origins) => do
    let values ← origins.mapM fun origin => do
      let extents := v.dynamicExtents b origin
      let (addr,rows) ← v.mappedDynamic b layers origin
      let len := (extents[0]?.map (·.len)).getD 0
      let nominal := (v.backing b addr len).map (·.pos)
      let mapped := (v.runtimeOrigin (some layers) b addr len).map (·.pos)
      return (origin,nominal,mapped,rows.toList.take 4)
    return (page,values) : Except String _)
