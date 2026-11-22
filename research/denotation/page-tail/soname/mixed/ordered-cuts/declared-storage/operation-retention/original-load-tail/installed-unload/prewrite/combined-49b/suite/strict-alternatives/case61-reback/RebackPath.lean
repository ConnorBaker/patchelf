module
public import Patchelf.Elf.InitialLoadTail
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Place an aligned second backing for the terminal LOAD when its runtime
    DYNAMIC extent includes the original pool beyond its first DT_NULL. -/
def rebackPath (src raw : ByteArray) (force : Bool) : Except String ByteArray := do
  let v ← view src
  let f := v.format
  let word := fun (s : Schema) i k => f.field src s i k
  let p := fun i => word f.program (v.phBase i)
  need (f.wide && !f.msb && v.objType == 3 && word f.header 0 .machine == 183 &&
    !raw.isEmpty && !raw.data.contains 0) "not a native ordinary path"
  let di ← uniqueIndex v.sections (·.kind == 6) "DYNAMIC section"
  let some dyn := v.sections[di]? | throw "missing DYNAMIC section"
  let some pool := v.sections[dyn.link]? | throw "missing DYNAMIC string pool"
  let data := pool.file.bytes src
  let rows ← f.rows src dyn.file
  let path := rows.filter fun (t,_) => t == 15 || t == 29
  let #[(tag,index)] := path | throw "expected one stored path"
  let (_,old) ← readRef data (tag,index)
  let pd ← uniqueIndex v.segments (·.kind == 2) "DYNAMIC segment"
  let ld ← uniqueIndex v.segments (fun h => h.kind == 1 && h.file.pos+h.file.len == src.size &&
    h.file.pos ≤ dyn.file.pos && h.file.pos ≤ pool.file.pos) "terminal LOAD"
  let some l := v.segments[ld]? | throw "missing LOAD"
  let load := l.file
  let addr := p ld .address
  let mapped := fun off => addr + (off-load.pos)
  let some d := v.segments[pd]? | throw "missing DYNAMIC segment"
  let extent := d.file
  need (pool.kind == 3 && pool.file.within src.size && dyn.file.within src.size &&
    extent.pos == dyn.file.pos && extent.pos+(rows.size+1)*f.dynamic.size ≤ pool.file.pos &&
    pool.file.pos+pool.file.len ≤ extent.pos+extent.len && extent.within src.size &&
    dyn.addr == mapped dyn.file.pos && pool.addr == mapped pool.file.pos &&
    p ld .fileSize == p ld .memorySize && (rows.filter (·.1 == 5)) == #[(5,pool.addr)] &&
    (rows.filter (·.1 == 10)) == #[(10,data.size)]) "pool is not in the dormant mapped extent"
  let pages ← activeWorlds v p .both
  let step := pages.foldl (fun n w => max n w.1) (max 1 (p ld .alignment))
  let shift := Layout.roundUp load.len step
  need (shift ≤ src.size && p ld .alignment ≤ step && shift % max 1 (p ld .alignment) == 0)
    "unavailable congruent backing"
  let zeros := fun n => ByteArray.mk (Array.replicate n 0)
  let erase := fun (b : ByteArray) i => (zeros (old.size+1)).copySlice 0 b i (old.size+1)
  let atIndex := if raw.size ≤ old.size then index else data.size
  let replacement := (raw.push 0).copySlice 0 (erase data index) atIndex (raw.size+1)
  let newPool := src.size+shift
  let mut out := erase src (pool.file.pos+index) ++ zeros (shift-load.len) ++ load.bytes src ++ replacement
  for (s,i) in v.segments.zipIdx do
    if i == ld || (s.kind != 1 && s.file.len != 0 && load.pos ≤ s.file.pos &&
        s.file.within src.size && p i .address == mapped s.file.pos) then
      out ← f.put out f.program (v.phBase i) .offset (s.file.pos+shift)
  for k in [Slot.fileSize,.memorySize] do
    out ← f.put out f.program (v.phBase ld) k (load.len+replacement.size)
  for (s,i) in v.sections.zipIdx do
    if i == dyn.link then
      for (k,n) in [(Slot.offset,newPool),(.address,mapped src.size),(.fileSize,replacement.size)] do
        out ← f.put out f.sectionTable (v.shBase i) k n
    else if word f.sectionTable (v.shBase i) .flags &&& 2 != 0 &&
        load.pos ≤ s.file.pos && s.file.within src.size && s.addr == mapped s.file.pos then
      out ← f.put out f.sectionTable (v.shBase i) .offset (s.file.pos+shift)
  for ((t,_),i) in rows.zipIdx do
    let base := dyn.file.pos+shift+i*f.dynamic.size
    if t == 5 then out ← f.put out f.dynamic base .value (mapped src.size)
    if t == 10 then out ← f.put out f.dynamic base .value replacement.size
    if t == tag then
      out ← f.put out f.dynamic base .tag (if force then 15 else 29)
      out ← f.put out f.dynamic base .value atIndex
  return out
end Patchelf.Elf.ClassView
