import ActualSelectorPair
open Patchelf.Elf ClassView StoredNeeded CacheRoles MappedPathSet Patchelf.Research

def checkSource (src : ByteArray) : Except String (Nat × Bool × Bool × String) := do
  let some s ← pathNameSource src | throw "absent source"
  let some (_,roles) := s.worlds.head? | throw "absent world"
  let some r := roles.head? | throw "absent role"
  let some i := r.rows.findIdx? (fun p => p.1 == 0x6ffffffe) | throw "absent version pointer"
  let old := r.rows[i]!.2
  let c := s.view.format.dynamic.locate .value (r.extent.pos+i*s.view.format.dynamic.size)
  let cell ← s.view.runtimeOrigin (some r.layers) src c.pos c.len
  let ws := [(cell,StoredNeeded.encode s.view.format c.len (old+16))]
  let some t ← pathNameSource (emit src ws) | throw "absent amended source"
  let some tr := (t.worlds.head?.map Prod.snd).bind List.head? | throw "absent amended role"
  let run (words : Words) := crossActive src words s.view s.view r.layers r.layers r.extent.pos r.extent.len rfl
  unless (run []).isOk do throw "stationary control refused"
  let .error reason := run ws | throw "unexpected erase acceptance"
  return (i,policies s == policies t,needs r.rows != needs tr.rows,reason)

def main (args : List String) : IO Unit := do
  for file in args do
    let result := checkSource (← IO.FS.readBinFile file)
    IO.println (repr result)
    unless (match result with | .ok (_,true,true,"changed dynamic row cell") => true | _ => false) do
      throw (IO.userError "unexpected result")
  let rows := #[(0x6ffffffe,8),(29,7),(0x6ffffffe,8),(0x6ffffffe,9)]
  for force in [false,true] do
    unless needs (rows.map (SearchRole.retag force)) == #[(0x6ffffffe,8),(0x6ffffffe,8),(0x6ffffffe,9)] do
      throw (IO.userError "ordered duplicates")
