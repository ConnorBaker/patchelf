import LayoutValidity
import PoolValidity
open Patchelf Elf ClassView MappedPathSet CLI
namespace TypedPlaced

/-- Append a fresh spelling at the original pool end. This uses the productive branch
    of replacePathAt, including its original numerical offset. -/
def freshPath (v : ValidElfFile) (raw : ByteArray) : ValidElfFile :=
  let pool := v.dynstr.toTable.appendPathBytes raw
  have size : pool.size=v.dynstr.size+raw.size+1 := by simp [pool,StringSection.size,StringTable.appendPathBytes,ByteArray.size_push]
  setPathInPool v true pool (by omega) ⟨v.dynstr.size,by omega⟩

theorem fresh_eq (v : ValidElfFile) (raw : ByteArray) (nonempty : v.dynstr.size≠0)
    (fresh : v.dynstr.findOffsetOf raw=none) : replacePathAt v true raw none = freshPath v raw := by
  simp only [replacePathAt,dif_neg nonempty,fresh,Id.run,pure,freshPath];rfl

private theorem initial (t : StringSection) (raw : ByteArray) (one : 0 < t.size) (zero : t.bytes[0]?=some 0) :
    (t.toTable.appendPathBytes raw).toTable.AbiWellFormed := by
  refine ⟨(t.toTable.appendPathBytes raw).wf,Or.inr ?_⟩
  change (((t.bytes ++ raw).push 0).data)[0]? = some 0
  change t.bytes.data[0]? = some 0 at zero
  have h : 0 < t.bytes.data.size := one
  have hp : 0 < (t.bytes.data ++ raw.data).size := by rw [Array.size_append];omega
  rw [ByteArray.data_push,ByteArray.data_append,Array.getElem?_push_lt hp,Array.getElem_append_left h]
  simpa only [Array.getElem?_eq_getElem h] using zero

private abbrev stamped (v : ValidElfFile) (e : ElfFile) :=
  Adapter.toElfFile e (freshPath v ByteArray.empty)

abbrev rowRead (s : Elf.Section) := (s.name,s.content)

private theorem asReads (a b : ElfFile) (name : b.header.shstrndx=a.header.shstrndx)
    (same : b.sections.map rowRead=a.sections.map rowRead) : a.SameSectionReads b where
  count := by simpa only [Array.size_map] using congrArg Array.size same
  nameTable := name
  row := by
    intro i hi hj
    have eq := congrArg (fun xs : Array _ => xs[i]?) same
    simpa only [Array.getElem?_map,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq] using eq

/-- Check the typed anchor once per original. The anchor's sole new byte terminates the
    spelling at the new RPATH offset. It is independent of the application request. -/
def anchor (e : ElfFile) (v : ValidElfFile) : ElfFile := stamped v e

/-- A single original representative suffices for every appended spelling, including
    requests of different lengths. The row correspondence is explicit and can
    be checked at the typed edit, before layout/encoding/restore. -/
theorem from_anchor (o : Options) (e : ElfFile) (s : PathNameSource) (v : ValidElfFile) (raw : ByteArray)
    (one : 0<v.dynstr.size) (zero : v.dynstr.bytes[0]?=some 0)
    (fresh : v.dynstr.findOffsetOf raw=none)
    (ref : (anchor e v).IsValid) (room : v.phdrs.size+1<UInt16.size) (i : Nat)
    (hi : i<(anchor e v).sections.size) (pick : (anchor e v).dynstrIdx=some i)
    (separate : i≠(anchor e v).header.shstrndx.toNat)
    (old : (anchor e v).sections[i].content=.strtab (v.dynstr.toTable.appendPathBytes ByteArray.empty).toTable)
    (rows : (Adapter.toElfFile e (freshPath v raw)).sections.map rowRead =
      ((anchor e v).updateSectionContent i (.strtab (v.dynstr.toTable.appendPathBytes raw).toTable)).sections.map rowRead) :
    (layout o e s v raw).IsValid := by
  let a := anchor e v
  let ds := (v.dynstr.toTable.appendPathBytes raw).toTable
  let t := a.updateSectionContent i (.strtab ds)
  let dst := Adapter.toElfFile e (freshPath v raw)
  have vnew : t.IsValid := pool_valid a i _ ds ref hi old pick separate (by simp [ds,StringTable.appendPathBytes,ByteArray.size_push]) (initial _ _ one zero)
  have h : t.SameSectionReads dst := asReads _ _ (by simp only [dst,t,a,ElfFile.updateSectionContent_header];rfl) rows
  have pr : dst.phdrs=t.phdrs := by simp only [dst,t,a,ElfFile.updateSectionContent_phdrs];rfl
  have hdr : dst.header=t.header := by simp only [dst,t,a,ElfFile.updateSectionContent_header];rfl
  have counts : dst.headerCountsConsistent := by
    simpa only [ElfFile.headerCountsConsistent,hdr,pr,h.count] using vnew.header_counts
  have pool : t.dynstr=some ds := by
    have ti : t.dynstrIdx=some i := (a.updateSectionContent_dynstrIdx _ _ separate).trans pick
    have inside : i<t.sections.size := by simp only [t,ElfFile.updateSectionContent_sections_size];exact hi
    simp only [ElfFile.dynstr,ti,ElfFile.contentAt,Option.bind_some,dif_pos inside,
      show t.sections[i]=_ from a.updateSectionContent_getElem_self _ _ hi inside]
  apply layout_valid (ds:=ds)
  all_goals rw [fresh_eq v raw (by omega) fresh]
  · exact h.valid vnew counts
  · exact h.dynstr.trans pool
  · exact room
end TypedPlaced
#print axioms TypedPlaced.from_anchor
