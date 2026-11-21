import Offers
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd NeededIndex

def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "source expected")
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile dest
  let some q := dependencyCursor src | throw (IO.userError "missing cursor")
  let .files a ← parseFlagArgs ["--replace-needed","libbar.so","libfoo.so","--output",dest,file] {} | throw (IO.userError "expected file request")
  let edit := DependencyEdit.request [] [] a.replacements
  let select := fun bs => do
    let final ← cacheRemovalPublication src bs (replacementAlternative a src) false
    checkDependencyRequest src final q a edit
    return final
  let .error msg := select src | throw (IO.userError "unexpected prior identity")
  let slots ← IO.ofExcept (dependencySlots src q edit)
  let final ← IO.ofExcept (select slots)
  unless final == out do throw (IO.userError "wrong priority or emitted bytes")
  let (_,ds,_) ← IO.ofExcept (physical src)
  IO.println s!"{(ds.map (·.2.length)).sum} candidate indices, {ds.length} offers, {(ds.map Prod.fst).eraseDups.length} slots; identity: {msg}; selected bytes={out.size}"
