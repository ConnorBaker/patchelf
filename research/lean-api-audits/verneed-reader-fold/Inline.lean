import Collect
namespace Patchelf.Elf.ClassView.PathVersionNeeds
open StoredNeeded
def sectionsInline (src : ByteArray) (v : View) : Except String (List (List Demand)) := do
  let f := v.format
  Array.toList <$> v.sections.zipIdx.filterMapM fun (sec,i) => do
    if sec.kind != 0x6ffffffe then return none
    let some pool := v.sections[sec.link]? | throw "missing section VERNEED pool"
    need (sec.file.within src.size && pool.kind == 3 && pool.file.within src.size)
      "invalid section VERNEED extent or pool"
    let count := f.field src f.sectionTable (v.shBase i) .info
    need (count ≤ sec.file.len/16) "section VERNEED count exceeds extent"
    let (words,_) ← (StoredNeeded.versions f sec.file sec.file.pos count).run src
    let strings : StringTable := ⟨pool.file.bytes src⟩
    let demands ← words.mapM fun word => do
      let some provider := strings.lookup (f.read src word.pos word.len)
        | throw "invalid section VERNEED provider"
      let (req,_) ← (StoredNeeded.requirement f sec.file ⟨true,word,strings,strings⟩).run src
      pure (demand provider req)
    return some demands

example : sectionsInline = sectionsFast := rfl
end Patchelf.Elf.ClassView.PathVersionNeeds
