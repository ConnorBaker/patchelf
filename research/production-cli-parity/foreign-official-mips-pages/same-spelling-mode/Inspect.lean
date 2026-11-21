import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView

def observe (a : ByteArray) (text : ByteArray) (tag : Nat) : Except String String := do
  let v ← view a
  let linked ← v.dynamicStrings a
  let plan ← mipsModePlan v a text tag
  let out ← DynamicRows.write a plan.1 plan.2
  let actual ← mipsPathMode v a text tag
  let fresh ← view actual
  let before ← v.mipsRoles a false
  let after ← fresh.mipsRoles actual false
  let nonempty ← v.worldValues a .both fun _ layers origins =>
    origins.mapM fun origin => do
      let (_,rows) ← v.mappedDynamic a layers origin
      return (← v.observeRelocationRows a (some layers) rows (fun _ _ t _ => t.records.size)).toList
  return s!"words={plan.1.map (fun (s,_) => (s.pos,s.len))}, frames={plan.2.length}, linked={(← fresh.dynamicStrings actual).filter (fun r => pathTag r.1)}, worlds={before.length}/{after.length}, projected={after.all fun (pg,rs) => (before.lookup pg).any fun old => rs == old.map (fun (dbg,vs) => (dbg,vs.map (fun (k,n) => if pathTag k then (tag,n) else (k,n))))}, licensed={out==actual}, rel={nonempty}, changedGuard={linked.any (fun (k,n) => pathTag k && n=="/nonexistent:$ORIGIN/libs".toUTF8)}, notes={(← v.runtimeCacheNotes a).length}"

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    for t in ["/nonexistent".toUTF8, "/nonexistent".toUTF8.push 0 ++ "Q".toUTF8] do
      match observe src t 29 with
      | .ok data => IO.println s!"{System.FilePath.fileName path} {t.size} {data}"
      | .error e => IO.println s!"{System.FilePath.fileName path} {t.size} refused: {e}"
