import Patchelf.CLI
import SyncLayout
open Patchelf.Elf
private def geometry (e : ElfFile) : String :=
  s!"headerPhdr={decide e.headerPhdrDisjoint} headerShdr={decide e.headerShdrDisjoint} phdrShdr={decide e.phdrShdrDisjoint} headerSection={decide e.headerSectionDisjoint} phdrSection={decide e.phdrSectionDisjoint}"
def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "INPUT TEXT")
  let src ← IO.FS.readBinFile file
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let before := parsed.elf
  let typed ← IO.ofExcept ((Adapter.ofElfFile before).mapError reprStr)
  let ⟨hSome⟩ ← IO.ofExcept (if h : typed.dynamic.isSome then .ok (PLift.up h) else .error "no dynamic")
  let edited := Adapter.toElfFile before (replacePathBytes src before typed false text.toUTF8 hSome none)
  let extension := PoolGrowth.extend? before edited
  let placed := extension.getD edited
  let lost := lostMappings before placed
  IO.println s!"extension={extension.isSome} lostMappings={lost.isSome} sourceLayoutValid={layoutAlreadyValid before} editedLayoutValid={layoutAlreadyValid edited}"
  IO.println s!"source:{geometry before}"
  IO.println s!"edited:{geometry edited}"
  IO.println s!"synced:{geometry (syncDtStrszInFile placed)}"
  IO.println s!"section0null={before.sections[0]?.any (·.type == Layout.ShType.SHT_NULL)}"
  IO.println s!"sourceSectionsApart={decide before.sectionsNonOverlapping} editedSectionsApart={decide edited.sectionsNonOverlapping}"
  for (s,i) in before.sections.zipIdx do
    if let some changed := edited.sections[i]? then
      if s.encodedSize != changed.encodedSize then
        IO.println s!"changedSection={i} kind={repr s.type} oldStart={s.offset.val} oldSize={s.encodedSize} newStart={changed.offset.val} newSize={changed.encodedSize}"
  if supports : lostMappings before placed = none ∧
      (∀ h : 0 < placed.sections.size, (placed.sections[0]'h).type = Layout.ShType.SHT_NULL) ∧
      placed.headerPhdrDisjoint ∧ placed.headerShdrDisjoint ∧ placed.phdrShdrDisjoint ∧
      placed.headerSectionDisjoint ∧ placed.phdrSectionDisjoint then
    let certified : {out : ElfFile // out.spliceRegionsDisjoint} :=
      ⟨prepLayoutForEncodeWith none (syncDtStrszInFile placed) (lostMappings before placed)
        (fun target => syncDtAddrTagsInFile target (placedAddress before target)),
       AllocationGeometry.edit_layout_disjoint none before edited supports.1
        supports.2.1 supports.2.2.1 supports.2.2.2.1 supports.2.2.2.2.1
        supports.2.2.2.2.2.1 supports.2.2.2.2.2.2⟩
    IO.println s!"sourceOnlyLayoutCertificate=true normalizedSections={certified.val.sections.size}"
  else IO.println "sourceOnlyLayoutCertificate=false"
  let e := syncDtStrszInFile placed
  let out := prepLayoutForEncodeWith none e lost (fun target => syncDtAddrTagsInFile target (placedAddress before target))
  IO.println s!"computedLayoutDisjoint={decide out.spliceRegionsDisjoint}"
