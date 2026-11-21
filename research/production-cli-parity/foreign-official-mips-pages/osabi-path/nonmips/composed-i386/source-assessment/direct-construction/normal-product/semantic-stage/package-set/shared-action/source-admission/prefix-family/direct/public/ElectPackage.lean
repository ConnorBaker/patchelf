import ElectNotes
import ElectImports
import PublicFamily
import Instance
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open ImportPlacement I386Construction Fields.Columns
namespace PrefixFamily

def extraReads (p : Model) (rows : Tags) (v : View) (src raw : ByteArray) (code : UInt8) (r : ReadRights p rows v src) :
    Except String (More p rows v src raw code r) := do
  let pages := layers p.v p.ph
  let obj ← objectWindows p src pages
  let note ← noteWindows p src
  let ⟨os⟩ ← osWindows p src v
  let ⟨abi,grow⟩ ← demand ((p.datum 8)[7]?=some code ∧ src.size≤p.size) "source header"
  let ⟨ctx,old⟩ ← getRead (ImportPlacement.original src)
  match h : ctx.capture with
  | .ok (.inr a) =>
    let syms ← symWindows p pages rows r.records.pair a raw
    let vers ← versionWindows p pages a (roleOf (roleAt p pages p.v.pht.pos r.ext rows) (usesOf p.format r.records.pair))
    return ⟨obj,note,os,abi,grow,ctx,old,a,h,syms,vers⟩
  | .error msg => throw msg
  | _ => throw "requires original versioned imports"

def nineReads (o : Source src raw) (t z tag : Nat) : Except String (Nine o t z tag) := do
  let ⟨refs,old⟩ ← getRead (refStrings (o.pool.file.bytes src) o.numeric pathStringTag)
  let ⟨allNames,seenNames⟩ ← getRead (o.v.stringRoles src pathStringTag)
  let ⟨eq,absent,keys⟩ ← demand (allNames=[refs,refs,refs] ∧ refs.filter (fun r => pathTag r.1)=#[] ∧
    pathStringTag tag=true ∧ (o.numeric[t]?).all (fun r => !pathStringTag r.1)=true ∧ (o.numeric[z]?).all (fun r => !pathStringTag r.1)=true) "original nine names/selector"
  return ⟨refs,old,seenNames.trans (congrArg Except.ok eq),absent,keys⟩

def packageReads (o : Source src raw) (owner : Words) (tab sz tag : Nat) (refs : StringRefs) (code : UInt8) :
    Except String (PackageReads o owner tab sz tag refs code) := do
  let layout ← electReads o owner tab sz tag refs
  let extra ← extraReads _ _ _ _ _ code layout.rights
  let n ← nineReads o tab sz tag
  let ⟨hdr,abi⟩ ← demand ((src[4]?=some 1 ∧ src[5]?=some 1 ∧ (Format.mk false (src[5]?==some 2)).field src
    (Format.mk false (src[5]?==some 2)).header 0 .machine=3) ∧ (code==src[7]!)=true) "original ABI must match"
  return ⟨layout,extra,n,hdr,abi⟩
end PrefixFamily
