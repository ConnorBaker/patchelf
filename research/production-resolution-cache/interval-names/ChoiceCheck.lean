import SliceRoles
import ElfTheory.NeededPool
open ElfTheory Editor.Header NeededRead NeededPool

def oldDemand (f : Ref → ByteArray → ByteArray) (r : Ref) : Family.Demand :=
  ⟨(r.word.pos,r.word.len), r.pool, f r⟩

private def compareFiles : IO Unit := do
  let mut tried := 0
  let mut accepts := 0
  let mut changed := 0
  let mut unframed := 0
  for src in [ByteArray.mk #[0,97,0,98,0], ⟨#[1,97,0,98,0]⟩, ⟨#[1,0,0,97,0]⟩] do
    let l : NeededRead.Layout := {pool := ⟨1,4⟩, slots := [], frame := []}
    for width in [0,1] do
      let left : Ref := ⟨.needed,⟨1,4⟩,⟨0,width⟩⟩
      for right in [Ref.mk .owner ⟨2,3⟩ ⟨0,1⟩, Ref.mk .owner ⟨1,3⟩ ⟨1,0⟩] do
        for refs in [[left],[left,right]] do
          for endPos in [0,2,4] do
            let window : Area := ⟨0,endPos⟩
            for keep in [[],[0],[2,8],[3,4]] do
              let allowed := writableBy l refs (fun r => (r.word.pos,r.word.len)) window keep
              let held := ((List.range src.size).filter (fun i => !allowed i)).map fun i => Area.mk i 1
              for wanted in [ByteArray.empty,"b".toUTF8,"a".toUTF8,"a\x00b".toUTF8] do
                let f := fun (r : Ref) (x : ByteArray) => if r.role == .needed then wanted else x
                let expect := Family.realize? src l refs (oldDemand f) window keep
                let actual := SliceRoles.solve src held refs f
                if actual != expect then throw <| IO.userError s!"mismatch at {tried}"
                tried := tried+1
                if actual.isSome then accepts := accepts+1
                if actual.isSome && actual != some src then changed := changed+1
                if SliceRoles.solve src [] refs f != expect then unframed := unframed+1
  IO.println s!"{tried} exact comparisons, {accepts} successes, {changed} changed, {unframed} different if original write permissions are omitted"

private def lateRefusal : IO Unit := do
  let src := ByteArray.mk (Array.replicate 30 0)
  let l : NeededRead.Layout := {pool := ⟨16,6⟩, slots := [], frame := []}
  let f (r : Ref) (x : ByteArray) := if r.role == .needed then x else "b".toUTF8
  let d := fun (r : Ref) => Family.Demand.mk (r.word.pos,r.word.len) r.pool (f r)
  for k in [1,2,3,4,5] do
    let rs := ((List.range k).map fun i => Ref.mk .needed l.pool ⟨i,1⟩) ++ [⟨.owner,⟨24,6⟩,⟨k,1⟩⟩]
    let t ← IO.monoMsNow
    if (Family.realize? src l rs d ⟨0,6⟩ []).isSome then throw (IO.userError "point accepted")
    let u ← IO.monoMsNow
    if (SliceRoles.solve src [⟨24,6⟩] rs f).isSome then throw (IO.userError "slices accepted")
    let v ← IO.monoMsNow
    IO.println s!"{k} earlier readers, 6 offsets each, legacy {u-t}ms and interval {v-u}ms"

def main : IO Unit := do
  compareFiles
  lateRefusal

