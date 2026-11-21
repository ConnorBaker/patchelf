module
public import DataCut
@[expose] public section
open Patchelf Elf ClassView
namespace PoolAppend.DataCut
def segments (before after : View) (src out : ByteArray) (next : Except String α) : Except String α := do
  for i in [:before.segments.size] do
    let some old := before.segments[i]? | throw "source segment"
    if old.kind != 0 && old.kind != 1 && old.kind != 2 && old.kind != 3 && old.kind != 6 && old.kind != 0x6474e552 then
      let some new := after.segments[i]? | throw "target segment"
      need (old.file.bytes src == new.file.bytes out) "retained segment bytes differ"
  next
def guarded (src text : ByteArray) (tag page : Nat) : Except String ByteArray := do
  let out ← run src text tag page
  let before ← view src
  let refs ← before.dynamicStrings src
  let after ← view out
  let names ← after.dynamicStrings out
  need (names == refs.push (tag,InterpSection.visible text) && (← runtimeStrings after out) == names) "dynamic readback differs"
  segments before after src out (do retainRuntimeRelocations src out; return out)
end PoolAppend.DataCut
