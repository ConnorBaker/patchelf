import Action
open Patchelf Patchelf.CLI Patchelf.Elf ClassView

def parsed (args : List String) : IO FlagArgs := do
  let .files a ← parseFlagArgs (args ++ ["input"]) {} | throw (IO.userError "expected files")
  return a

def main : IO Unit := do
  let base := "fixtures/matrix/"
  let set := ["--set-rpath","$ORIGIN/new"]
  let r := ["--replace-needed","libhiapi.so","libnextx.so"]
  let q := ["--replace-needed","libnextx.so","libthird.so"]
  let cases := [("front",set++r),("back",r++set),("chain",set++r++q),
    ("cycle",r++["--replace-needed","libnextx.so","libhiapi.so"]++set),
    ("override",set++r++["--replace-needed","libhiapi.so","libthird.so"]),
    ("missing",set++q),("same",set++["--replace-needed","libhiapi.so","libhiapi.so"])]
  for (name,args) in cases do
    let a ← parsed args
    let src ← IO.FS.readBinFile (base++"source.so")
    let out ← IO.FS.readBinFile (base++"updated-"++name++".so")
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source")
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "no target")
    let wanted ← IO.ofExcept (CompoundAction.expected a src s ((a.pathValue "--set-rpath").getD {}) false)
    let versions ← IO.ofExcept (PathVersionNeeds.atSource src s)
    let targetVersions ← IO.ofExcept (PathVersionNeeds.atSource out t)
    let sv ← IO.ofExcept (view src)
    let sourceRefs ← IO.ofExcept (sv.stringRoles src)
    unless sourceRefs.all (fun refs => sonameRequest refs "libconsumer.so".toUTF8 == refs) do
      throw (IO.userError "SONAME is not an identity on this source")
    let identitySoname ← parsed (args++["--set-soname","libconsumer.so"])
    let identityGoal ← IO.ofExcept (CompoundAction.expected identitySoname src s ((a.pathValue "--set-rpath").getD {}) false)
    let equal := MappedPathSet.normalize t.meaning == wanted
    let versionEqual := CompoundAction.versionRequest a versions == targetVersions
    IO.println s!"{name}: actual-final={equal} versions={versionEqual} identity-soname={identityGoal==wanted}"
    unless equal && versionEqual && identityGoal==wanted do throw (IO.userError "action mismatch")
