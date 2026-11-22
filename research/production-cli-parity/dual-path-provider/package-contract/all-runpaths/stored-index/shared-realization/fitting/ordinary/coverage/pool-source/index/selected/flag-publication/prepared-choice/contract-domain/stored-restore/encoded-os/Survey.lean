import LayoutTable
import LayoutCommit
import SourceLayout
open Patchelf Elf ClassView Encoder Writer CLI StoredPolicy
def main (args : List String) : IO Unit := do
  let [file,output] := args | throw (IO.userError "source output")
  let b ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let raw := "$ORIGIN/../lib".toUTF8
  let witness ← IO.ofExcept (sourceLayout b raw e)
  let (actual,i,lo,hi) := witness.val
  let some dyn := e.dynamic | throw (IO.userError "no dynamic")
  let some pool := e.dynstr | throw (IO.userError "no pool")
  let edit := grownFile e dyn pool i lo hi raw
  let t := selectedTable e edit
  let compact := let p := (PoolGrowth.extend? e edit).getD edit
                 prepLayoutForEncodeWith none (syncDtStrszInFile p) (lostMappings e p)
                   (fun z => syncDtAddrTagsInFile z (placedAddress e z)) false
  let project := viewTables t.header.write (encodedFileSize t)
    (fun z pos => z.field (writeArray ProgramHeader.write t.phdrs) z.program (pos-t.header.phoff.val))
    (fun z pos => z.field (writeArray SectionHeader.write (t.sections.map toShdr)) z.sectionTable (pos-t.header.shoff.val))
  let v ← IO.ofExcept project
  IO.println s!"row {i} slot [{lo},{hi}) coherent {decide t.dynStrszCoherent} disjoint {decide t.spliceRegionsDisjoint} old phoff {e.header.phoff.val} compact {compact.header.phoff.val} chosen {t.header.phoff.val} sht {e.header.shoff.val}->{t.header.shoff.val}, view matches {(view actual).toOption == some v}, chosen bytes {actual == encodeBody t}"
  for h in v.segments do
    if h.kind >= 0x60000000 && h.kind <= 0x6fffffff && h.kind != 0x6474e551 && h.kind != 0x6474e552 then
      IO.println s!"OS {h.kind} position {h.file.pos} length {h.file.len}, first actual {actual[h.file.pos]?} header {t.header.write[h.file.pos]?}"
  let actualRefs := (osPathPayloads b).toOption.bind fun xs => (osPathPayloads actual).toOption.map (fun ys => xs==ys)
  let .ok (.bytes outputFile) := replaceMultiplePathsBytes {forceRpath:=true} b e raw | throw (IO.userError "ordinary producer")
  unless actual == outputFile do throw (IO.userError "writer differs from source layout")
  IO.FS.writeBinFile output actual
  let result := LayoutOS.fromOriginal b raw e
  IO.println s!"complete OS compare {repr actualRefs}; qualified agrees {(actualRefs==some true)==result.isOk}"
  IO.println s!"original qualification {match result with | .ok _ => "accepted" | .error why => why}"
