import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement

private def checkPair (src dst provider : ByteArray) : Except String (List (Nat × Nat) × Option String) := do
  let names := [("libchoice.so".toUTF8,provider)]
  let text := "$ORIGIN/a".toUTF8
  let some s ← elect src | throw "missing source"
  let base := (occurrencePlan src names s).toOption.getD []
  let some t ← elect dst | throw "missing destination"
  let (owners,versions) ← interpret src
  checkObservation true (owners.map (action names),versions) dst
  checkPathStringRoles src dst (some (29,text)) names pathStringTag
  retainForeignOperands src dst
  need (s.objectData == t.objectData && rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles [])
    "mapped object or version interpretation differs"
  let failure := match mixedPathPlan src text names s with
    | .error reason => some reason
    | .ok _ => none
  return ((base.map fun (span,b) => (span.pos,index s.view.format b)).eraseDups, failure)

#eval show IO Unit from do
  for base in ((← IO.getEnv "PATH_STORAGE_CASES").getD "").splitOn "\n" do
    let source ← IO.FS.readBinFile (base ++ ".src")
    let result ← IO.FS.readBinFile (base ++ ".out")
    let (words,problem) ← IO.ofExcept (checkPair source result (if base.endsWith "suffix" then "a".toUTF8 else "VER_2".toUTF8))
    IO.println s!"{System.FilePath.mk base |>.fileName}: source dependency choices {words}, mixed planner {repr problem}"
