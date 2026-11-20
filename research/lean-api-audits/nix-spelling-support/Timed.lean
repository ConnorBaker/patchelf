import Projection
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let (_,versions) ← IO.ofExcept (versionResources src s)
  IO.println s!"version reads={versions.length}"
  let objects := (← IO.ofExcept (objectLocationsWith s.view src (256^s.view.format.word) false (structuredObject src s))).filter (·.file.isSome)
  let areas := (← IO.ofExcept (pools src s)).map Prod.snd
  for (_,rs) in s.worlds.take 1 do
    for r in rs.take 1 do
      let actual ← IO.ofExcept (runtimeObjects src s r)
      let mem := (objects++actual).map (·.memory)
      let endpoints := (areas.map (fun a => (a.pos,a.len))).eraseDups
      let mut active := 0
      for a in areas do
        for l in r.layers do
          let lo := max a.pos l.fileBase
          let hi := min (a.pos+a.len) (l.fileBase+l.fileVA.len)
          if lo<hi && mem.any (fun m => m.overlaps ⟨l.fileVA.pos + (lo-l.fileBase),hi-lo⟩) then active := active+1
      IO.println s!"objects={mem.length} fields={areas.length} distinct={endpoints} layers={r.layers.length} candidate-intersections={active}"
