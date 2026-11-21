import FreshSource
import RuntimeRoster
open Patchelf Elf ClassView I386Image StoredNeeded MappedPathSet PoolSource SingleSource
def key (r : PathNameRole) := do
  let addr ← symCoord r
  return (addr,bound r)
def mmap (r : PathNameRole) := r.layers.map fun l =>
  (l.fileVA.pos,l.fileVA.len,l.fileBase,l.zeroVA.pos,l.zeroVA.len,l.readable,l.hasFile)
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    let q ← IO.ofExcept (acquire b "$ORIGIN/../lib".toUTF8 true)
    let a ← IO.monoMsNow
    let ⟨s,_⟩ ← IO.ofExcept (SourceReads.fresh q)
    let stop ← IO.monoMsNow
    let before := q.s.worlds
    let now := s.worlds
    let origins := fun (ls : List (Nat × List PathNameRole)) => ls.mapM fun (p,rs) => do
      return (p,← rs.mapM key)
    let x ← IO.ofExcept (origins before)
    let y ← IO.ofExcept (origins now)
    let paired := (before.zip now).flatMap fun (a,b) => a.2.zip b.2
    let changed := paired.countP (fun (a,b) => mmap a != mmap b)
    let out := image q.p b
    let originalObjects ← IO.ofExcept (before.mapM fun (_,rs) => rs.mapM fun r => runtimeObjects b q.s r)
    let finalObjects ← IO.ofExcept (now.mapM fun (_,rs) => rs.mapM fun r => runtimeObjects out s r)
    let locations := fun (xs : List (List (List ObjectLocation))) =>
      xs.map fun rs => rs.map fun os => os.map fun o => (o.symbol,o.memory.pos,o.memory.len)
    IO.println s!"sectionsChanged={s.view.sections != q.s.view.sections} layersChanged={changed}/{paired.length} rosterEqual={locations originalObjects==locations finalObjects}"
    IO.println s!"{f} {repr y}; equal={x==y}; projection {stop-a}ms"
