import Patchelf.Elf.MappedPathSet
import Hull
open Patchelf Elf ClassView MappedPathSet

def controls : IO Unit := do
  let a : LoadPages := ⟨⟨100,4⟩,2,⟨0,0⟩,true,true⟩
  let cells : List Span := [⟨0,10⟩]
  let obs : List Span := [⟨100,3⟩,⟨101,3⟩]
  let b := {a with fileBase := 6}
  for (name,layers,size) in [
    ("same", [a,a],20), ("shadow",[a,b],20), ("unreadable",[a,{b with readable:=false}],20),
    ("zero",[a,{b with zeroVA := ⟨100,4⟩}],20), ("partial EOF",[a],3),
    ("backing page",[a,{b with fileBase:=4096}],3)] do
    let old := mappedObjectReads layers size obs cells
    let new := hull layers size obs cells
    let render := fun (r : Except String (List Span)) => r.map (List.map Span.pos)
    unless toString (repr (render old)) == toString (repr (render new)) do throw (IO.userError name)
    IO.println s!"{name} {repr (render new)}"

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← controls
  let [file,start,mode] := args | throw (IO.userError "FILE TAIL_START old|hull")
  let src ← IO.FS.readBinFile file
  let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "roles")
  let some lo := start.toNat? | throw (IO.userError "offset")
  let noteEnd ← IO.ofExcept (noteReadEnd src)
  unless noteEnd ≤ lo do throw (IO.userError "note contributes to body")
  let span : Span := ⟨lo,src.size-lo⟩
  let objects ← IO.ofExcept (pathObjects src source)
  let mut support := []
  let mut count := 0
  let mut nanos := 0
  for (_,roles) in source.worlds do
    for role in roles do
      let actual ← IO.ofExcept (runtimeObjects src source role)
      let roster := (objects ++ actual).map (·.memory)
      count := count + role.layers.length * span.len
      let t ← IO.monoNanosNow
      let step := if mode=="old" then mappedObjectReads else hull
      let reads ← IO.ofExcept (step role.layers src.size roster [span])
      let endTime ← IO.monoNanosNow
      nanos := nanos + (endTime-t)
      support := reads.map Span.pos :: support
  IO.println s!"{count} {nanos} {repr support}"
