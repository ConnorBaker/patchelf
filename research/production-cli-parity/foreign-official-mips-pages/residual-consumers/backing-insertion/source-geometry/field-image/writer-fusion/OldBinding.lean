import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion
def originalRoom (v : View) (source target : ByteArray) (area : Span) (page : Nat) :
    Except String (Nat × ByteArray) := do
  let f := v.format
  let sections := v.sections.filter (fun s => s.kind != 8 && s.file.len != 0)
  let headers := #[v.ehdr,v.pht,v.sht]
  for i in [:headers.size] do
    let some h := headers[i]? | throw "header index"
    need (!headers[:i].toArray.any (·.overlaps h) &&
      !sections.any (fun s => h.overlaps s.file)) "overlapping ELF metadata"
  for i in [:sections.size] do
    let some s := sections[i]? | throw "section index"
    need (!sections[:i].toArray.any (fun t => s.file.overlaps t.file)) "overlapping sections"
  let occupied := headers ++ sections.map (·.file) ++ v.segments.map (·.file)
  if area.within source.size && !occupied.any (·.overlaps area) &&
      (area.bytes source).data.all (· == 0) then return (0,target)
  let cut := area.pos
  need (cut ≤ source.size && !occupied.any (fun s => s.pos < cut && cut < s.pos+s.len))
    "insertion splits existing backing"
  let mut alignment := page
  for i in [:v.segments.size] do
    let p := f.field source f.program (v.phBase i)
    if p .offset ≥ cut then alignment := Nat.lcm alignment (max 1 (p .alignment))
  for i in [:v.sections.size] do
    let sh := f.field source f.sectionTable (v.shBase i)
    if sh .offset ≥ cut then alignment := Nat.lcm alignment (max 1 (sh .alignment))
  let advance := Layout.roundUp area.len alignment
  need (advance ≤ 16*1024*1024) "insertion exceeds supported backing budget"
  let mut out := target
  for (slot,origin) in [(Slot.phoff,v.pht.pos),(.shoff,v.sht.pos)] do
    if origin ≥ cut then out ← f.put out f.header 0 slot (origin+advance)
  for i in [:v.segments.size] do
    let base := v.phBase i
    let origin := f.field source f.program base .offset
    if origin ≥ cut then out ← f.put out f.program base .offset (origin+advance)
  for i in [:v.sections.size] do
    let base := v.shBase i
    let origin := f.field source f.sectionTable base .offset
    if origin ≥ cut then out ← f.put out f.sectionTable base .offset (origin+advance)
  return (advance,out)

theorem old_binding (v source target area page) : originalRoom v source target area page = makeRoom v source target area page := rfl
#print axioms old_binding
end Patchelf.Research.FieldFusion
