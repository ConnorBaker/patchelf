import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView
def result (r : Except String α) := match r with | .ok _ => "ok" | .error e => e
def main (args : List String) : IO Unit := do
  for path in args do
    let bs ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view bs)
    let prog := fun i => v.format.field bs v.format.program (v.phBase i)
    let rows := (List.range v.segments.size).map prog
    let loads := rows.filter fun p => p .kind == 1
    IO.println path
    for g in [4096,8192] do
      let layers := loads.map (loadPages g)
      let ph := mainPhtAddress v.pht loads
      let dso := glibcPhtAddress v.pht rows layers
      let origins := phtOrigins v.pht layers [some ph,dso]
      let names := origins.bind fun elems => elems.mapM (v.mappedRefs bs layers)
      IO.println s!"{g} congruent={loads.all (fun p => p .address%g == p .offset%g)} origins={repr origins} mappedRefs={result names}"
    IO.println s!"cacheWorlds={result (checkedPages v prog)}"
    let proposed := setClassPath (bs.set! 7 3) "$ORIGIN/libs".toUTF8 false none 8192 false
    IO.println s!"setClassPath={result proposed}"
    if let .ok out := proposed then
      IO.println s!"cachePublication={result (Patchelf.CLI.cachePublication bs out (fun _ => .error "none"))}"
