import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw <| IO.userError "two files required"
  let ps := [("libchoice.so".toUTF8,"foo.so".toUTF8)]
  let mut readings := #[]
  for file in [src,dst] do
    let b ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view b)
    let rows ← IO.ofExcept (v.stringRoles b pathStringTag)
    let some subject ← IO.ofExcept (elect b) | throw <| IO.userError "missing elected roles"
    IO.println (rows.map (fun rs => rs.toList.map fun (k,n) => (k,String.fromUTF8! n)),
      subject.roles.map fun r => r.requirements.map fun e => (String.fromUTF8! e.provider,e.requirement.2.map fun a=>String.fromUTF8! a.2.2.2.1))
    readings := readings.push (rows,subject)
  let some (old,s) := readings[0]? | throw <| IO.userError "missing source"
  let some (fresh,t) := readings[1]? | throw <| IO.userError "missing destination"
  unless fresh == old.map (Array.map fun (k,n) => (k,if k==1 then rename ps n else n)) &&
      s.objectData == t.objectData && rolesMeaning s.view.format s.roles ps == rolesMeaning t.view.format t.roles [] do
    throw <| IO.userError "file observations differ"
