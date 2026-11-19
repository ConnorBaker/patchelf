import SourceDynamicExtents
import GapExpectedPrograms
import InsertionContext
open ElfDenotation Growth Growth.FormatSpec LocalRoles.RoleCore GapInsertion NameOnly.RuntimeCore

private def inspect (src : Buffer) (path : Text) : Except String String := do
  let doc ← DirectBoundary.readBoundary src
  let rows := doc.image.programs.zipIdx
  let [(rw,wi)] := rows.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "RW owner"
  let [(relro,li)] := rows.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "RELRO owner"
  let watch ← InsertionContext.watch src doc
  let context := (InsertionContext.observe src doc watch).map (fun _ => true)
  let width := requestedDynamicSize doc .runpath path
  let s := rw.address.val
  let upper := (relro.address.val+relro.memorySize.val)/65536*65536
  let slack := prefixSlack src doc.image rw relro wi li width
  let e := sourceBacking true src doc .runpath path rw relro wi li
  let [(rx,ri)] := rows.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "RX owner"
  let [(dyn,di)] := rows.filter (fun (p,_) => p.kind.val == 2) | throw "DYNAMIC"
  let (sym, got, ss) ← PathWindowEdit.qualifiedSites src doc
  let ps ← PathWindowEdit.poolSectionSite src doc
  let assignments := sourceFields true src doc .runpath path rx rw relro ri wi li di sym got ss ps
  let flags (i : Nat) (p : Program) := decide (ProgramColumnsCompatible src doc.image.order
    (doc.image.header.phoff.val+i*56) assignments (fun col => col != 1) p)
  let desired := {relro with address := GapExpectedPrograms.word (relro.address.val-e), memorySize := GapExpectedPrograms.word (relro.memorySize.val+e)}
  let protection := decide (ProgramColumnsCompatible src doc.image.order
    (doc.image.header.phoff.val+li*56) assignments (fun col => !(col == 3 || col == 6)) desired)
  return s!"flags={flags wi rw}/{flags di dyn} relroColumns={protection} context={repr context} width={width} slack={slack} headroom={upper-s} backing={e} retainedStart={decide (e ≤ s%4096)} coveredEnd={decide (s-e+width ≤ upper)}"

def main (args : List String) : IO Unit := do
  let req :: files := args | throw (IO.userError "RUNPATH FILE...")
  let text := req.toUTF8.data.toList
  if valid : ∀ b ∈ text, b ≠ 0 then
    for file in files do
      let bytes ← IO.FS.readBinFile file
      IO.println s!"{(System.FilePath.mk file).fileName.getD file}: {repr (inspect (Buffer.ofByteArray bytes) ⟨text,valid⟩)}"
  else throw (IO.userError "NUL")
