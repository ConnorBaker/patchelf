import ObjectAcceptance
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport Original2038

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "source")
  let b ← IO.FS.readBinFile path
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  let e := (← IO.ofExcept ((parse b).mapError parseErrorMessage)).elf
  let some s := (← IO.ofExcept (pathNameSource b)) | throw (IO.userError "missing roles")
  let some (AddPathRequest.uniform derived) := addPathRequest? a b e | throw (IO.userError "nonuniform")
  let some text := derived.pathValue "--set-rpath" | throw (IO.userError "missing text")
  let v ← IO.ofExcept (view b)
  let reads ← IO.ofExcept (objectProtectionAt b s (.ok [v.pht]))
  let go (keep : List Span) : Except String String := do
    let q ← offer b text keep
    let ⟨some s,hs⟩ ← marked (pathNameSource b) | throw "missing roles"
    let r ← retained q s hs
    return s!"{r.old.1.length} declared; {r.old.2.length} page groups; old/target DYNAMIC differ: {(s.linked.map (·.extent)) != (r.now.linked.map (·.extent))}"
  for keep in [[],reads] do
    let prod := BootstrapPrefix.insert b text [] keep
    let check := prod >>= fun out => checkAppendReady b out e s (fun _ => text) text
    IO.println (repr (keep.length,go keep,check))
