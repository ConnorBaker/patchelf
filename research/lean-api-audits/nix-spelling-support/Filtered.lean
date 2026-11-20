import Projection
import FastLicense
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace PoolReview
def mayMeet (l : LoadPages) (f : Span) (objects : List Span) : Bool :=
  let lo := max f.pos l.fileBase
  let hi := min (f.pos+f.len) (l.fileBase+l.fileVA.len)
  lo < hi && objects.any (fun obj => obj.overlaps ⟨l.fileVA.pos+(lo-l.fileBase),hi-lo⟩)

def narrowObjects (src : ByteArray) (s : PathNameSource) : Except String (List Span) := do
  let objs := (← objectLocationsWith s.view src (256^s.view.format.word) false (structuredObject src s)).filter (·.file.isSome)
  let mut reads := objs.filterMap (·.file)
  let areas := (← pools src s).map Prod.snd
  for (_,rs) in s.worlds do
    for r in rs do
      let actual ← runtimeObjects src s r
      let mem := (objs ++ actual).map (·.memory)
      let possible := areas.filter (fun a => r.layers.any (fun l => mayMeet l a mem))
      reads := actual.filterMap (·.file) ++ (← mappedObjectReads r.layers src.size mem possible) ++ reads
  return reads

end PoolReview
