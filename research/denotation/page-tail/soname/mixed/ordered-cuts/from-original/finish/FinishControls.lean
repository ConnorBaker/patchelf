import SupportedFinish
import Registered
open Patchelf Elf Encoder Writer ClassView MappedPathSet StoredNeeded I386Image OriginalField
private def alter (m : Moved.Image src) (ws : Words) : Moved.Image src :=
  {m with clean := emit m.clean ws,combinedWords := ws++m.combinedWords,
          clean_eq := by rw [m.clean_eq];simp only [emit,List.foldr_append]}

def main (args : List String) : IO Unit := do
  let [source,stem,request] := args | throw (IO.userError "source output-stem request")
  let src ← IO.FS.readBinFile source
  let .ok c := fromOriginal src request.toUTF8 | throw (IO.userError "unqualified original")
  let .ok ⟨m,_⟩ := completed src c.parsed.elf c.roles c.original c.reads c.image |
    throw (IO.userError "unqualified restoration")
  IO.FS.writeBinFile (stem++".encoded") (encodeBody c.image)
  IO.FS.writeBinFile (stem++".restored") m.clean
  IO.println s!"cut={c.cut} typed={((encodeBody c.image).size)} restored={m.clean.size}"
  let .ok v := view m.clean | throw (IO.userError "fresh view")
  let some syms := v.sections.find? (·.kind==11) | throw (IO.userError "missing dynsym")
  let row := syms.file.pos+v.format.symbol.size
  let n := v.format.field m.clean v.format.symbol row .link
  let info := (v.format.symbol.locate .info row).pos
  let size := (v.format.sectionTable.locate .fileSize (v.shBase n)).pos
  let base := (v.format.sectionTable.locate .address (v.shBase n)).pos
  let value := (v.format.symbol.locate .value row).pos
  let val := v.format.field m.clean v.format.symbol row .value
  let some owner := v.sections[n]? | throw (IO.userError "missing symbol owner")
  let displacement := val-owner.addr
  let byte (p n : Nat) := ((⟨p,1⟩ : Span),ByteArray.mk #[n.toUInt8])
  let word (p n : Nat) := ((⟨p,8⟩ : Span),writeU64 n.toUInt64)
  for (label,ws,allow,equivalent) in [
      ("shared-origin-same",[byte info 0x11],true,true),
      ("binding-high",[byte info 0x21],true,true),
      ("tls-low",[byte info 0x16],false,false),
      ("ends-after",[word size (displacement+1)],true,true),
      ("ends-at",[word size displacement],false,false),
      ("translate-together",[word base (owner.addr+1),word value (val+1)],false,true)] do
    let candidate := alter m ws
    let support := (Symbols.retained candidate).isOk
    let some names := (ownedSectionSymbols src).toOption | throw (IO.userError "source symbol read")
    let actual := (ownedSectionSymbols candidate.clean).toOption == some names
    unless support==allow && actual==equivalent do
      throw (IO.userError s!"{label}: support={support}, observer={actual}")
    IO.println s!"{label} support={support} observer={actual}"
