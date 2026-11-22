import FreshAdd
import RecordRows
open Patchelf Elf ClassView StoredNeeded StoredMeaning StoredMapped CLI
private def check (src : ByteArray) : Except String (Nat × Bool × Bool) := do
  let some s ← pathNameSource src | throw "no path source"
  let v := s.view
  let k := v.format.dynamic.size
  for r in s.worlds.flatMap Prod.snd do
    let d := r.extent
    match h : v.runtimeOrigin (some r.layers) src d.pos (d.len/k*k) with
    | .ok _ => continue
    | .error _ =>
      for i in [:r.rows.size] do
        let pos := d.pos+i*k
        if (v.runtimeOrigin (some r.layers) src pos k).isOk then continue
        let cell := v.runtimeBytes (some r.layers) src pos k
        return (i,cell.isOk,(segmented src [] v r.layers d h r.rows).isOk)
  throw "no split active record"
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one source required")
  IO.println (repr (← IO.ofExcept (check (← IO.FS.readBinFile file))))
