import SourceWriteMask
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization GapInsertion UsefulConstruction
private def inspect (source : Buffer) (path : Text) : Except String String := do
  let before ← DirectBoundary.readBoundary source
  let image := before.image
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "RX selection"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "RW selection"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "RELRO selection"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "DYNAMIC selection"
  let prep ← preparePath before (some (.runpath,path))
  let backing := sourceBacking true source before .runpath path rw relro wi li
  let allocation := sourceAllocation true source before .runpath path rx rw relro dyn wi li prep.val
  let comp ← terminatedPathDynamic allocation before prep.val
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites source before
  let ps ← PathWindowEdit.poolSectionSite source before
  let xs := sourceFields true source before .runpath path rx rw relro ri wi li di sym got ss ps
  let post ← (xs.drop 17).mapM fun (off,value) =>
    wireDemand source.size off 8 ((scalar64 image.order).symm (UInt64.ofNat value))
  let rows ← rowDemands source.size image.order (dynamic .elf64) (rw.offset.val-backing) comp.wireRows
  let pool ← wireDemand source.size (rx.offset.val+rx.fileSize.val) prep.val.pool.bytes.size
    (fun i => prep.val.pool.bytes[i.val])
  let programs ← GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before .runpath path)
    (requestedDynamicSize before .runpath path) backing image.programs
  let pht ← rowDemands source.size image.order (program .elf64) image.header.phoff.val
    (programs.map (programValuesEquiv .elf64).symm)
  let suffix := post ++ (rows ++ [pool])
  let initial := applyAssignments pht (fun i => source.byte i.val)
  let fits := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  let header := TypedGapInsertion.headerMask? before (pht++suffix)
  let columns := SelectedSuffix.compatible? image.order image.header initial suffix fits
  return s!"source-only;post={post.length};dynamic={rows.length};pht={pht.length};backing={backing};header={header};columns={columns}"
def main (args : List String) : IO Unit := do
  let [input,text] := args | throw (IO.userError "SOURCE TEXT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let bytes := text.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match inspect source ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error error => IO.println s!"error:{error}"
  else throw (IO.userError "NUL")
