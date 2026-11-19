import TrailingReactivation
import RuntimeGOT
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore
open SharedDocument StrippedRemoval RequestedEffects

def guardRanges (before : DirectBoundary.Boundary src) (got : Option RuntimeGOT.Referent) :
    List (Nat × Nat) :=
  let image := before.image
  let h := image.header
  let foreign := image.sections.rows.zipIdx.filterMap fun (s,i) =>
    if i != image.layout.binding.index && SectionVersions.field s .kind != 8 then
      some (SectionVersions.field s .offset,SectionVersions.field s .fileSize)
    else none
  [(0,64),(h.phoff.val,h.phnum.val*56),(h.shoff.val,h.shnum.val*64)] ++
    DirectBoundary.protectedRanges before ++ foreign ++ got.toList.map (fun r => (r.offset,8))

/-- Source resource checker for one further DYNAMIC row at a shared physical start. -/
def check (src : Buffer) (before : DirectBoundary.Boundary src) : Except String Unit := do
  let i := before.image
  let n := i.dynamic.rows.length
  require ((n+2)*16 ≤ i.layout.program.fileSize.val &&
    (n+2)*16 ≤ SectionVersions.field i.layout.sectionRow .fileSize) "both DYNAMIC views need a following slot"
  let got ← RuntimeGOT.observe src
  let off := position before n
  require ((guardRanges before got.got).all fun (start,len) => len == 0 || decide (Apart start len off 8))
    "candidate tag overlaps an elected source observation"

def candidate (src : Buffer) (mode : PathMode) (text : Text) : Except String Buffer := do
  let before ← DirectBoundary.readBoundary src
  check src before
  TrailingReactivation.activate src mode text

end ElfDenotation.DirectSlot
