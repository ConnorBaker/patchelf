import VersionQueryInclusion
open Acquisition Editor Editor.Header Editor.Versions
deriving instance BEq for Except

private def little : Format := ⟨true,false⟩
private def writes (p : Nat) (fields : List (Nat × Nat × Nat)) :=
  fields.map fun (d,n,w) => (p+d,little.encode n w)
private def header (p next aux file : Nat) :=
  writes p [(0,1,2),(2,1,2),(4,file,4),(8,aux,4),(12,next,4)]
private def aux (p name : Nat) := writes p [(8,name,4)]
private def fixture (packed overlap : Bool) :=
  let second := if packed then 16 else 32
  let child := if !packed || overlap then 16 else 32
  emit ⟨Array.replicate 64 0⟩ (header 0 second child 10 ++ header second 0 (48-second) 12 ++ (if overlap then [] else aux child 11) ++ aux 48 13)

#eval show IO Unit from do
  for (p,o) in [(false,false),(true,false),(true,true)] do
    let b := fixture p o
    let old := (formerWordQuery little 64 0 64 2 false).run
    let new := (wordQuery little 64 0 64 2 false).run
    let offsets := [0,if p then 32 else 16,if p then 16 else 32,48]
    let expected := List.zipWith (fun (a : Nat) (i : Nat) =>
        let parent := i%2 == 0
        (parent,a+(if parent then 4 else 8),10+i)) offsets (List.range 4)
    let err := Except.error "invalid version record count"
    unless (new.run b == (if o then err else .ok expected)) &&
        (old.run b == (if p then err else .ok expected)) do throw <| IO.userError "elect"
    let ot := old.spans b |>.map fun a => (a.pos,a.len)
    let nt := new.spans b |>.map fun a => (a.pos,a.len)
    unless (if !p then nt == ot else ot.isPrefixOf nt && nt.length > ot.length) do
      throw <| IO.userError "read trace"
    IO.println s!"packed {p}, overlapping {o}, old {ot.length} reads, new {nt.length} reads"
  let b := fixture true false
  let get := fun (p : Nat) => do
    let _ ← field little p 4
    if p == 40 then throw "callback rejected first auxiliary name"
    return p
  unless ((layout get little 64 0 64 2 false).run.run b == .error "invalid version record count") do
    throw <| IO.userError "first exception"
