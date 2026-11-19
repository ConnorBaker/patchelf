module
public import Patchelf.Elf.ClassPlacement
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Stable source-row compaction. MIPS_RLD_MAP_REL denotes a displacement
    from its own runtime slot; moving that slot preserves its referent. -/
def removeDynamicStrings (input : ByteArray) (libs : List String) (paths : Bool := false) :
    Except String ByteArray := do
  let v ← view input
  let f := v.format
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let refs ← v.dynamicStrings input
  need ((← runtimeStrings v input) == refs) "source runtime string meanings differ"
  let rows ← f.rows input dyn.file
  let table : StringTable := ⟨pool.file.bytes input⟩
  let names := libs.map String.toUTF8
  let mut out := input
  let mut keep := 0
  for i in [:rows.size] do
    let some (tag,value) := rows[i]? | throw "dynamic row index"
    let drop ← if tag == 1 then do
      let some name := table.lookup value | throw "invalid NEEDED name"
      pure (names.contains name)
    else pure (paths && (tag == 15 || tag == 29))
    if drop then continue
    let src := dyn.file.pos + i*f.dynamic.size
    let dst := dyn.file.pos + keep*f.dynamic.size
    if keep != i then
      out := input.copySlice src out dst f.dynamic.size
      if tag == 0x70000035 then
        out ← f.put out f.dynamic dst .value ((value+(i-keep)*f.dynamic.size) % 256^f.word)
    keep := keep+1
  if keep == rows.size then return input
  let terminal := dyn.file.pos+rows.size*f.dynamic.size
  out := input.copySlice terminal out (dyn.file.pos+keep*f.dynamic.size) f.dynamic.size
  let tail := ByteArray.mk (Array.replicate ((rows.size-keep)*f.dynamic.size) 0)
  out := tail.copySlice 0 out (dyn.file.pos+(keep+1)*f.dynamic.size) tail.size
  let target ← view out
  let expected := refs.filter fun (tag,text) =>
    !(tag == 1 && names.contains text || paths && (tag == 15 || tag == 29))
  need ((← target.dynamicStrings out) == expected && (← runtimeStrings target out) == expected)
    "NEEDED removal readback differs"
  return out

/-- Match the existing command semantics: sorted distinct additions precede
    the retained dependency sequence, including its original duplicates. -/
def addDynamicNeeded (input : ByteArray) (libs : List String) (page : Nat)
    (keepOld : Bool) : Except String ByteArray := do
  let mut out := input
  for lib in libs.eraseDups.mergeSort.reverse do
    out ← insertDynamicString out lib.toUTF8 1 true none page keepOld
  return out
end Patchelf.Elf.ClassView
