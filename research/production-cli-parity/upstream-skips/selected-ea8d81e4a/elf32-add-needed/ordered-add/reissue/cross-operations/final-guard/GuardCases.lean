import Names
import OriginalPrimary
import OriginalGuards
open Patchelf Elf CLI ClassView I386Image StoredNeeded OrderedAdd CompiledDependencies DependencyGuard

def acquire (src : ByteArray) (name : ByteArray) (direct : Bool) (test : Option (Nat × Bool) := none) := do
  let primary ← planNeededRemoval src [name] false
  let v := primary.source
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let before ← v.format.rows src dyn.file
  let rows := before.filter (CacheRemoval.keepKey (pool.file.bytes src) [name])
  let some q := dependencyCursor src | throw "no retained source cursor"
  let some ls := v.i386Pages src | throw "missing pages"
  let anchor ← v.activeRuntimeRows src q.pos q.len (some ls)
  let span ← v.runtimeOrigin (some ls) src q.pos ((anchor.size+1)*v.format.dynamic.size)
  let (addr,bytes) ← v.mappedPool src ls anchor
  let poolSpan ← v.runtimeOrigin (some ls) src addr bytes.size
  let extra ← neededAssignments src v.format ⟨span,anchor,poolSpan⟩ [name] false
  let extra := match test with
    | none => extra
    | some (pos,change) =>
      let y := src[pos]?.getD 0
      (⟨pos,1⟩,ByteArray.mk #[if change then y^^^1 else y]) :: extra
  if direct then
    let _ ← originalWords src (extra++primary.words) pool v.format rows
    pure ()
  else
    let _ ← wordGuards src primary.words extra pool v.format rows
    pure ()
  let mid := emit src primary.words
  return (mid == emit mid extra,extra.length)

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    for n in ["libfoo.so","libbar.so"] do
      for direct in [false,true] do
        IO.println s!"{path} {n} direct={direct} {repr (acquire src n.toUTF8 direct)}"
    if path.endsWith "add-needed-anchor.2" then
      for pos in [0x344,0x21a,0x370] do
        for change in [false,true] do
          IO.println s!"control pos={pos} change={change} {repr (acquire src "libfoo.so".toUTF8 false (some (pos,change)))}"
