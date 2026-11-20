import ImportReadBatch
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport CacheRoles
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let some names ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing symbols")
  let some r := names.worlds[0]?.bind (fun w => w.2[0]?) | throw (IO.userError "missing role")
  let some (_,addr) := (defRoots r)[0]? | throw (IO.userError "missing VERDEF")
  let s ← IO.ofExcept (names.view.runtimeOrigin (some r.layers) src addr 20)
  for (label,ws) in [("baseline",([] : Words)),("same",[(⟨s.pos,1⟩,src.extract s.pos (s.pos+1))]),
       ("different",[(⟨s.pos,1⟩,ByteArray.mk #[src[s.pos]! ^^^ 1])])] do
    let cell ← IO.ofExcept (licensedCell src ws)
    let result := keepImports src ws names.view names.view r r rfl rfl rfl rfl rfl
      (importReadBatch src ws names.view names.view r r cell)
    IO.println s!"{label}: roots={(defRoots r).size}, uses={r.uses.size}, rootVA={addr}, physical={s.pos}, certified={result.isOk}"
    if result.isOk != (label != "different") then throw (IO.userError "unexpected classification")
