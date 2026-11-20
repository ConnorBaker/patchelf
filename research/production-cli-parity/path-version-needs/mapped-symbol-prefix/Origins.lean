import Shared
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for arg in args do
    let bs ← IO.FS.readBinFile arg
    let .ok (some s) := pathNameSource bs | throw (IO.userError "source election failed")
    let v := s.view
    for (page,roles) in s.worlds do
      for r in roles do
        let .ok a := dynamicValue r.rows 6 "" "" | throw (IO.userError "missing symbol address")
        let .ok c := v.runtimeNameCounts64 bs r.layers r.rows | throw (IO.userError "count election failed")
        let bounds := [c.sysvDeclared,c.sysvExports,c.gnuExports,some c.rela,some c.jmprel]
        let sections := v.sections.filter fun sec => sec.kind == 11 && sec.addr == a
        let widths := (sections.map (·.file.len)).toList ++ (bounds.filterMap id).map (·*v.format.symbol.size)
        let some (root,_) := symbolPrefix v bs r.layers a v.format r.pool (sections[0]?.map (·.file.len))
          | throw (IO.userError "no affine seed")
        unless widths.all (fun n => n ≤ root.len && (v.runtimeOrigin (some r.layers) bs a n).toOption.map (fun s => (s.pos,s.len)) == some (root.pos,n)) do
          throw (IO.userError "coverage failure")
        IO.println s!"page={page} pht={r.phtOrigin} sym={a} file={root.pos} widths={widths}"
