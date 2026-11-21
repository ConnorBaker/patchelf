import ExactSchedule
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded DependencyComparison
def main (args : List String) : IO Unit := do
  for path in args do
    let s ← IO.FS.readBinFile path
    let some q := dependencyCursor s | throw (IO.userError "no cursor")
    let ls := ["libfoo.so".toUTF8]
    let e := DependencyEdit.request [] ls []
    let ns := keptDynamicStrings ls false
    let old := exactCheckRoles true s s q e ns
    let shared : Except String Unit := do
      let _ ← (noRuntimeCache s.size).run s
      checkDependencyRoles s s q e ns
    IO.println (path++" old="++reprStr old++" shared="++reprStr shared)
