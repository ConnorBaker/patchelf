import StoredSonameCommand
open Patchelf.Elf ClassView Patchelf.Research StoredSoname

def inspect (extent : Nat) (src text dst : ByteArray) : Except String String := do
  let v ← view src
  let names := (← v.stringRoles src).map fun rs => (sonameMeaning rs).map String.fromUTF8!
  let a ← prepareCommand extent src text
  let o := StoredNeeded.emit src a.plan.words
  let some l := (SonameVerdef.Linked.observe dst).toOption | throw "linked observer"
  let some r := (SonameVerdef.Runtime.observe extent dst).toOption | throw "runtime observer"
  unless o == dst && (← setClassSoname src text 4096 false) == dst &&
      r == a.runtime.seen && l.names == a.linked.seen.names && l.rows == a.linked.seen.rows do
    throw "public output or definitions changed"
  let count (x : SonameRole) := (x.rows.filter (·.1 == 14)).size
  return s!"before={names} winner={(a.plan.linking.index,a.plan.running.index)} occurrences={(count a.plan.linked,count a.plan.runtime)} destinations={(a.plan.linking.dest,a.plan.running.dest)} names={(l.names.size,r.2.size)}"

def checkSonames (rows : List (List String)) : IO Unit := do
  for row in rows do
    let [label,i,n,t,o] := row | throw (IO.userError "expected five TSV fields")
    let src ← IO.FS.readBinFile i
    let dst ← IO.FS.readBinFile o
    match inspect n.toNat! src t.toUTF8 dst with
    | .ok line => IO.println s!"{label}\tok\t{line}"
    | .error e => IO.println s!"{label}\trefused\t{e}"
