import Ranges
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded VersionWord.Joint
def main (args : List String) : IO Unit := do
  let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8),("other.so".toUTF8,"libchoice.so".toUTF8)]
  for path in args do
    let src ← IO.FS.readBinFile path
    let obs : Except String _ := do
      let o ← owner src
      let (_,ss) ← (noRuntimeCache src.size).run src
      let pres := ss.map fun s => (s.pos,s.len)
      let counter := ss.findSome? fun s => (List.range s.len).findSome? fun i =>
        let p : Span := ⟨s.pos+i,4⟩
        if p.within src.size && MappedVersym.pointerAllowed o.source.view [o.main,o.opened] p && s.overlaps p then some p.pos else none
      let pointers ← o.source.roles.mapM fun role => do
        let rs := role.dynamic.2
        let some ix := rs.findIdx? (fun x => x.1 == 0x6ffffffe) | throw "missing VERNEED"
        let v := o.source.view
        let ptr := v.format.dynamic.locate .value (role.dynamic.1 + ix*v.format.dynamic.size)
        let p ← v.runtimeOrigin (some o.source.layers) src ptr.pos ptr.len
        let some t := role.symbols.table? | throw "missing VERSYM"
        return (p.pos,t.pointer.pos)
      let old := match cacheWinners src pairs o with
        | .ok _ => "accepted" | .error e => e
      return (pres,counter,pointers,old)
    match obs with | .error e => IO.println (path,e) | .ok x => IO.println (repr (path,x))
