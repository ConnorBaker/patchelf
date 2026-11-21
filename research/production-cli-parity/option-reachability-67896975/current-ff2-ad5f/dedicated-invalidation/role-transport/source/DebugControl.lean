import BothGuards
open Patchelf Elf ClassView StoredNeeded
def runOne (b : ByteArray) := do
  let names := ["libfoo.so".toUTF8]
  let v ← view b
  let plan ← cacheErasure b
  let dep ← planNeededRemoval b names false
  let stage := emit b dep.words
  let dyn ← v.section b ".dynamic"
  let rs ← v.format.rows stage dyn.file
  let some i := CacheRemoval.index rs | throw "no relocated debugger slot"
  let word := v.format.dynamic.locate .value (dyn.file.pos+i*v.format.dynamic.size)
  let delta := (word,encode v.format word.len (rs[i]!.2 + 4))
  let writes := dep.words.map fun ((s,data) : Span × ByteArray) =>
    if s.pos≤word.pos && word.pos+word.len≤s.pos+s.len then
      (s,delta.2.copySlice 0 data (word.pos-s.pos) word.len)
    else (s,data)
  let out := plan.val.output (emit b writes)
  let action := some (keptDynamicStrings names false)
  let a : CLI.FlagArgs := {values:=[("--remove-needed",.inl "libfoo.so")]}
  return (word.pos,CacheRemoval.publication b (plan.val.words++writes) names |>.map (fun _ => ()),
    CacheRemoval.retained b plan.val writes names |>.map (fun _ => ()),
    CLI.publishedMipsRoles a {} b out action,retainCacheRemovalRoles b out)
def main (args : List String) : IO Unit := do
  for path in args do IO.println (repr (runOne (← IO.FS.readBinFile path)))
