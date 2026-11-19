import SourceEntries
import RowPayload
import TypedPlacement
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView SourceStage ClassWrites ProductionRemoval

/-- Data selected on the original input by the two parsers. All typed
source resources are attached to those selections. -/
structure TypedInput (src : ByteArray) (s : String) where
  h : ElfHeader
  g : Growth (sourceFile src h)
  v : View
  p : PathPlacement
  pool : ClassView.Section
  str : StringTable
  pre : Array DynEntry
  stop : DynEntry
  roles : Roles (sourceFile src h) g str (pre.push stop)
  resources : SourceGeometry (sourceFile src h) g
  free : FreeOwners v src p.ds
  fit : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value
  tables : TypedTables.SourceTables v p src (str.append s).1.bytes h
  present : sectionPayloadRoom src h g v p (str.append s).1.bytes
  ds : p.ds = g.pool.val
  pos : p.off = g.pos
  load : p.load = g.owner.val
  ownerSize : p.loadSize = (sourceFile src h).phdrs[g.owner].filesz.val + g.extra
  backed : (sourceFile src h).phdrs[g.owner].memsz = (sourceFile src h).phdrs[g.owner].filesz
  poolSize : p.poolSize = (str.append s).1.bytes.size
  request : g.requestBytes = s.toUTF8.size
  fitsWord : str.bytes.size < 2^64

namespace TypedInput
variable {src : ByteArray} {s : String}
abbrev payload (i : TypedInput src s) := (i.str.append s).1.bytes
abbrev before (i : TypedInput src s) := originalStage i.v src i.p i.pool i.payload
abbrev after (i : TypedInput src s) (mid : ByteArray) := copyPool i.payload mid i.p.off
abbrev rows (i : TypedInput src s) (force : Bool) := TypedDynamic.insert i.pre
  (UInt64.ofNat i.p.addr) (UInt64.ofNat i.payload.size) (if force then .rpath else .runpath)
  (UInt64.ofNat i.str.bytes.size) i.stop

private theorem sourceDecoded (i : TypedInput src s) :
    let sh := wireSection src i.h i.g.dynamic
    Decode.decodeDynamic src sh.offset.val (sh.size.val/16) = i.pre.push i.stop := by
  let sh := wireSection src i.h i.g.dynamic
  have rc : (sectionFromShdr src sh).content = .dynamic (i.pre.push i.stop) := by
    simpa only [Fin.getElem_fin,sourceFile,sectionsFromShdrs,Array.getElem_map,
      Decode.decodeShdrs_getElem,sh,wireSection] using i.roles.dynContent
  have k := (sectionFromShdr_type src sh).symm.trans (congrArg SectionContent.type rc)
  change sh.type = Layout.ShType.SHT_DYNAMIC at k
  change decodeSectionContent src sh = _ at rc
  simpa [decodeSectionContent,k,Layout.ShType.SHT_DYNAMIC,Layout.ShType.SHT_STRTAB,
      Layout.ShType.SHT_NOBITS,Layout.dynEntrySize] using rc
/-- The old semantic prefix is read from actual physical occurrences of
the selected source DYNAMIC. -/
theorem grounding (i : TypedInput src s)
    (binding : i.p.dynamic.pos = (wireSection src i.h i.g.dynamic).offset.val)
    (j : Nat) (hj : j < i.pre.size) :
    Decode.decodeDynEntry src (i.p.dynamic.pos+j*16) = i.pre[j] := by
  let sh := wireSection src i.h i.g.dynamic
  have all := sourceDecoded i
  change Decode.decodeDynamic src sh.offset.val (sh.size.val/16) = i.pre.push i.stop at all
  rw [binding]
  have h : j < (Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).size := by rw [all]; simp; omega
  have read := decoded_entry src sh.offset.val (sh.size.val/16) j h
  simpa only [all,Array.getElem_push_lt hj] using read

theorem terminal (i : TypedInput src s)
    (binding : i.p.dynamic.pos = (wireSection src i.h i.g.dynamic).offset.val) :
    Decode.decodeDynEntry src (i.p.dynamic.pos+i.pre.size*16) = i.stop := by
  let sh := wireSection src i.h i.g.dynamic
  have all := sourceDecoded i
  change Decode.decodeDynamic src sh.offset.val (sh.size.val/16) = i.pre.push i.stop at all
  rw [binding]
  have h : i.pre.size < (Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).size := by rw [all]; simp
  have read := decoded_entry src sh.offset.val (sh.size.val/16) i.pre.size h
  simpa [all] using read

/-- Internal boundary between the typed changed-table reader and every
remaining ordinary parser/validator check. -/
theorem accepts (i : TypedInput src s) (force : Bool) (mid : ByteArray) (stage : i.before = .ok mid)
    (table : let dst := i.after mid
             let sh := wireSection dst i.h i.g.dynamic
             Decode.decodeDynamic dst sh.offset.val (sh.size.val / Layout.dynEntrySize) = i.rows force) :
    validateBytes (i.after mid) = .ok () := by
  obtain ⟨m,run,t⟩ := TypedTables.stage_tables i.v i.p src i.payload i.pool i.tables i.free i.fit
  rw [show originalStage i.v src i.p i.pool i.payload = .ok mid from stage] at run
  cases run
  let out := i.after mid
  have heads := payloadHeaders_of_tables t i.ds i.poolSize
  let w := original_payload_rows src mid i.h i.g i.v i.p i.pool i.str s _ _ i.roles i.free i.fit
    i.tables.fits i.present stage heads table
  have place := t.placement i.g w i.ds i.pos i.load i.ownerSize i.backed
  have own := entries_from_source i.roles i.resources.loadable.toIsValid s (UInt64.ofNat i.p.addr) force i.fitsWord
  have count : (i.rows force).size = (i.pre.push i.stop).size + 1 := by simp [rows]
  have bytes := StringTable.append_size i.str s
  have valid := PayloadRows.valid i.roles w i.resources.loadable.toIsValid own (StringTable.append_wellFormed i.str s) (by omega)
  have parsed := parsed_source out i.h t.header valid
  apply (validateBytes_iff _).mpr
  unfold IsLoadableBytes
  rw [parsed]
  apply (validate_iff _).mp
  exact passes _ ⟨_,valid⟩ i.g i.resources (PayloadRows.geometry i.roles w place (by simpa only [i.request] using bytes) count)

end TypedInput
end Patchelf.Research.ProductionInsertion
