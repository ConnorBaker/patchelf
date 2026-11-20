import Equivalence
import CheckTables
namespace VerdefAdequacy
open Patchelf.Elf ClassView
def beforeSharingSelected (v : View) (bs : ByteArray) : Except String VersionDefinitions := do
  let f := v.format
  let dyn ← v.section bs ".dynamic"
  let pool ← v.section bs ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let ix ← uniqueIndex v.sections (·.kind == 0x6ffffffd) "GNU version-definition section"
  let some defs := v.sections[ix]? | throw "missing GNU version definitions"
  let di ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let p := f.field bs f.program (v.phBase di)
  need (dyn.kind == 6 && pool.kind == 3 && dyn.link == ds && defs.link == ds &&
    dyn.addr == p .address && dyn.file.pos == p .offset &&
    (← v.oldBacking bs dyn.addr dyn.file.len) == dyn.file) "inconsistent version-definition DYNAMIC"
  let runtime := Span.mk (p .offset) (p .fileSize)
  need ((← v.oldBacking bs (p .address) runtime.len) == runtime) "inconsistent runtime DYNAMIC backing"
  let active ← f.rows bs runtime
  need ((← f.rows bs dyn.file) == active) "section and runtime DYNAMIC entries differ"
  let count ← versionDefinitionTagValue active 0x6ffffffd
  need ((← versionDefinitionTagValue active 5) == pool.addr && (← versionDefinitionTagValue active 10) == pool.file.len &&
    (← v.oldBacking bs pool.addr pool.file.len) == pool.file) "inconsistent version-definition string pool"
  need ((← versionDefinitionTagValue active 0x6ffffffc) == defs.addr &&
    count == f.field bs f.sectionTable (v.shBase ix) .info &&
    (← v.oldBacking bs defs.addr defs.file.len) == defs.file) "inconsistent version-definition owner"
  let rows := defs.file.bytes bs
  return ⟨ix,rows,← originalNames f rows count ⟨pool.file.bytes bs⟩⟩

def beforeSharingRead (input : ByteArray) :=
  oldView input >>= fun v => beforeSharingSelected v input


theorem dense_selected (v : View) (bs : ByteArray) : beforeSharingSelected v bs = originalSelected v bs := by
  unfold beforeSharingSelected originalSelected
  simp only [preserves_backing]
  rfl

theorem before_sharing_agree (bytes : ByteArray) :
    (readVersionDefinitions bytes).toOption = (beforeSharingRead bytes).toOption := by
  simpa only [beforeSharingRead,preserves_view,dense_selected,originalRead] using read_agree bytes
end VerdefAdequacy
