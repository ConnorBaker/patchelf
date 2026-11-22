import Direct
import ActualCaller
open Patchelf Elf CLI ClassView StoredNeeded MappedPathSet FieldAssignments
def main (args : List String) : IO UInt32 := do
  let [file,dest] := args | return 2
  let b ← IO.FS.readBinFile file
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8),("--output",.inl dest)],files := #[file]}
  let opts : Options := {outputPath := some ⟨dest⟩}
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let some (.perRole s arg named) := addPathRequest? a b e | throw <| IO.userError "expected rolewise ADD"
  for (label,make) in [("old",prepare b s 29),("direct",DirectField.prepareDirect b s 29)] do
    match make with
    | .error why => IO.println s!"{label}: {why}"
    | .ok p =>
      let some site := namedAppendIndex? e s.view.format | return 3
      let p := {p with sites := p.sites.push site}
      let goals := ((s.linked.toList ++ s.worlds.flatMap Prod.snd).map fun r =>
        appendPathComponent ((ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.getD {}) arg).toArray.push named
      let some chosen ← IO.ofExcept (PathIndex.prepare p.sites arg (fun _ => true) goals p.sites.toList) | return 4
      let targets := (chosen.map fun (r,i) => (r.field.pos,i)).eraseDups
      IO.println s!"{label}: {p.fixed.length} fixed, {p.reads.length} reads, targets={repr targets}, tags={repr ((p.fixed.filter fun (a,_) => a.len == 8).map (fun (a,v) => (a.pos,v.data[0]?))).eraseDups}"
  for (label,step) in [("old",storedRoleAppend),("direct",DirectField.ordinary)] do
    let ready := step a opts b e s arg named
    IO.println s!"{label} ready={repr (ready.map ByteArray.size)}"
    let path := dest++"."++label
    let actual : FlagArgs := {a with values := [("--add-rpath",.inr arg),("--output",.inl path)]}
    IO.FS.writeBinFile path "sentinel".toUTF8
    try
      withProducer step actual {outputPath:=some ⟨path⟩} ⟨file⟩
      IO.println s!"{label} commit"
    catch ex => IO.println s!"{label} refuses: {ex}"
  return 0
