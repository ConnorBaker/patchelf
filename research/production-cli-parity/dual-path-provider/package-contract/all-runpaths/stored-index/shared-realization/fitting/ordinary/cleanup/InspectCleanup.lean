import OrdinaryCleanup
open Patchelf.Elf ClassView MappedPathSet
namespace InspectCleanup

def original (b : ByteArray) : IO PathNameSource := do
  let some roles ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing original roles")
  return roles

def status (src cand w : ByteArray) : IO Unit := do
  let roles ← original src
  let cleaned := cleanup src roles cand
  let applied := cleaned.toOption.getD cand
  let inspected := check src roles w true cand
  let finished := finish src roles w true cand
  IO.println s!"supported={supported roles} bounded={bounded roles} linkedPoolSizes={roles.linked.map (·.pool.size)}"
  IO.println s!"cleanupOK={cleaned.isOk} same={applied == cand} checkOK={inspected.isOk} finishOK={finished.isOk} finishSame={finished.toOption == some cand}"
  if applied != cand then
    for i in [:cand.size] do
      if cand[i]? != applied[i]? then IO.println s!"changed {i} {cand[i]!.toNat} {applied[i]!.toNat}"

end InspectCleanup

def main (args : List String) : IO Unit := do
  match args with
  | ["qualify",file,text,out] =>
    let src ← IO.FS.readBinFile file
    let pick ← IO.ofExcept (PackageRpath.Fitting.beforeCheck {forceRpath := true} src text.toUTF8)
    IO.FS.writeBinFile out pick.val.2.2.val
  | ["inspect",file,text,candidate] =>
    InspectCleanup.status (← IO.FS.readBinFile file) (← IO.FS.readBinFile candidate) text.toUTF8
  | _ => throw (IO.userError "qualify SOURCE TEXT DEST or inspect SOURCE TEXT CANDIDATE")
