import Dispatch

open Patchelf Elf ClassView FixedOrigin.GrowingNames

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def meaning (a : Except String (Option PathNameSource)) :=
  a.map (Option.map PathNameSource.meaning)

private def roles (a : Except String (Option PathNameSource)) :=
  (a.toOption.bind id).map (fun s => s.worlds.map (fun w => (w.1,w.2.length)))

private def counts (n : Nat) := [65536,32768,16384,8192,4096].map (fun page => (page,n))

private def error? (a : Except String α) : Option String :=
  match a with
  | .ok _ => none
  | .error e => some e

private def probe (dir : System.FilePath) (label : String) : IO Unit := do
  let b ← IO.FS.readBinFile (dir / label)
  let old := pathNameSourceFor .both b
  if label == "short" || label == "x86" then
    check (match old with | .ok none => true | _ => false) s!"{label} eligibility"
    IO.println s!"{label}: ordinary eligibility returned none"
    return
  let f ← IO.ofExcept (identify (b.extract 0 16))
  check (!eligible f b) s!"{label} unexpectedly ineligible"
  let v ← IO.ofExcept (view b)
  let q := StoredDispatch.fields v f b
  if label == "bad-coordinate" then
    let message := some "expected one runtime string-table coordinate"
    check (error? old == message && error? q == message && error? (StoredDispatch.readWorlds v f b) == message)
      "single bad runtime coordinate"
    IO.println "bad-coordinate: ordinary, fields and worlds all report expected one runtime string-table coordinate"
    return
  if label == "bad-link" then
    let message := some "missing linked string table"
    check (error? old == message && error? q == message && (StoredDispatch.readWorlds v f b).isOk)
      "single bad linked section"
    IO.println "bad-link: ordinary and fields report missing linked string table. Worlds alone succeed"
    return
  if label == "two-bad" then
    let sectionError := some "missing linked string table"
    check (error? old == sectionError && error? q == sectionError) "section error order"
    check (error? (StoredDispatch.readWorlds v f b) == some "expected one runtime string-table coordinate")
      "independent world error"
    IO.println "two-bad: ordinary and fields: missing linked string table. Worlds first: expected one runtime string-table coordinate"
    return
  let .ok (some a) := meaning old | throw (IO.userError s!"{label} missing ordinary meaning")
  let .ok (some c) := meaning q | throw (IO.userError s!"{label} missing factored meaning")
  check (a == c) s!"{label} complete meanings differ"
  check (roles old == some (counts 2) && roles q == some (counts 2) &&
    roles (pathNameSourceFor .linuxMain b) == some (counts 1) &&
    roles (pathNameSourceFor .glibcOpened b) == some (counts 1)) s!"{label} page or mode multiplicity"
  IO.println s!"{label}: complete both-mode meanings agree. Ordered role counts at 65536,32768,16384,8192,4096 bytes: both 2/2/2/2/2, Linux 1/1/1/1/1, glibc 1/1/1/1/1"

def main (argv : List String) : IO Unit := do
  let [directory] := argv | throw (IO.userError "fixture directory")
  for label in ["strict","two-changed","bad-link","bad-coordinate","two-bad","x86","short"] do probe directory label
