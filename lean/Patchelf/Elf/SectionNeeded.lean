module

public import Patchelf.Elf.StoredNeeded

@[expose] public section
namespace Patchelf.Elf.SectionNeeded
open ClassView StoredNeeded

def linked (v : View) (bs : ByteArray) (s : ClassView.Section) : Except String StringTable := do
  let some pool := v.sections[s.link]? | throw "invalid NEEDED section link"
  need (pool.kind == 3 && pool.file.within bs.size) "invalid linked NEEDED string table"
  return ⟨pool.file.bytes bs⟩

/-- With no PT_DYNAMIC, a section occurrence has only its numerically linked name.
    Both tuple positions carry that one value so the common substitution acts pointwise. -/
def interpret (bs : ByteArray) : Except String (List Value × VersionRequirements) := do
  let v ← view bs
  need (!(v.segments.any (·.kind == 2))) "section-only replacement requires absence of PT_DYNAMIC"
  let i ← uniqueIndex v.sections (·.kind == 6) "SHT_DYNAMIC"
  let some dyn := v.sections[i]? | throw "missing SHT_DYNAMIC"
  let ds ← linked v bs dyn
  let rows ← v.format.rows bs dyn.file
  let needed ← ((rows.toList.filter (·.1 == 1)).mapM fun (_,index) => do
    let some name := ds.lookup index | throw "invalid DT_NEEDED string reference"
    return (false,name,name))
  if !(v.sections.any (·.kind == 0x6ffffffe)) then return (needed,[])
  let k ← uniqueIndex v.sections (·.kind == 0x6ffffffe) "SHT_GNU_VERNEED"
  let some vr := v.sections[k]? | throw "missing version needs"
  let pool ← linked v bs vr
  let count := v.format.field bs v.format.sectionTable (v.shBase k) .info
  need (count > 0 && count ≤ vr.file.len/16) "invalid section version need count"
  let (words,_) ← (versions v.format vr.file vr.file.pos count).run bs
  let pairs ← words.mapM fun w => do
    let s : Site := ⟨true,w,pool,pool⟩
    let owner ← decode v.format s (w.bytes bs)
    let (aux,_) ← (requirement v.format vr.file s).run bs
    return (owner,aux)
  return (needed ++ pairs.map Prod.fst,pairs.map Prod.snd)

end Patchelf.Elf.SectionNeeded
