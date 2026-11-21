import RuntimeRoster
open Patchelf Elf ClassView I386Image StoredNeeded MappedPathSet PoolSource SingleSource
def observations (src : ByteArray) := do
  let some s ← pathNameSource src | throw "no source"
  let some (_,r::_) := s.worlds.head? | throw "no world"
  let a ← symCoord r
  let f := s.view.format
  let decl := (s.view.sections.filter (fun (sec : ClassView.Section) => sec.kind==11 && sec.addr==a)).foldl (fun n (sec : ClassView.Section) => max n (sec.file.len/f.symbol.size)) 0
  let cf ← s.view.runtimeNameCounts64 src r.layers r.rows
  let objs ← runtimeObjects src s r
  let pretend ← runtimeObjects src s {r with symbols := #[Array.replicate decl none]}
  return (decl,bound r,cf.gnuExports,objs.map (fun (o : ObjectLocation) => o.symbol),pretend.map (fun (o : ObjectLocation) => o.symbol))
def main (args : List String) : IO Unit := do
  for f in args do
    IO.println s!"{f}: {repr (← IO.ofExcept (observations (← IO.FS.readBinFile f)))}"
