import PairReads
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI VersionSupport.MovedPool
namespace Patchelf.Research.FreshPath

structure SourceEdit (src : ByteArray) (text : ByteArray) (opts : Options) where
  pe : ParsedElf
  input : parse src = .ok pe
  v : ValidElfFile
  adapter : Adapter.ofElfFile pe.elf = .ok v
  dyn : DynamicSection v.dynstr
  dynamic : v.dynamic = some dyn
  pool : StringTable
  stringTable : pe.elf.dynstr = some pool
  physical : requirePathPool src pe.elf = .ok ()
  populated : pe.elf.dynstr.any (·.bytes.isEmpty) = false ∧
    (pe.elf.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0) = false
  row : DynEntry
  single : (pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[row]
  differs : ((pe.elf.dynstr.bind (·.lookup row.value.toNat)) == some text) = false
  mode : (row.tag != (if opts.forceRpath then DynTag.rpath else .runpath) &&
    (pe.elf.dynstr.bind (·.lookup row.value.toNat)).any (fun old => text.size ≤ old.size)) = false
  noDefs : pe.elf.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false
  i : Nat
  sec : Patchelf.Elf.Section
  index : pe.elf.dynamicIdx = some i
  sectionOK : pe.elf.sections[i]? = some sec
  before : PathStrings
  original : refs pool.bytes (slice src (sec.offset.val,sec.encodedSize)) = .ok before
  clear : (sizeOwners src pe.elf i sec).isEmpty = true
  long : ((exclusiveSlotAt? src pe.elf v row none (some text)).bind Prod.snd).all
    (fun p => decide (p.stop < text.size)) = true

abbrev SourceEdit.edit (e : SourceEdit src text opts) := Adapter.toElfFile e.pe.elf
  (replacePathAt e.v opts.forceRpath text ((exclusiveSlotAt? src e.pe.elf e.v e.row none (some text)).map Prod.fst))

abbrev SourceEdit.placement (e : SourceEdit src text opts) :=
  planned opts.pageSize src e.pe.elf e.edit (selected opts.pageSize src e.pe.elf e.edit)

structure GrowthResources (src : ByteArray) (text : String) (opts : Options) (q : Span) where
  source : SourceEdit src text.toUTF8 opts
  dynamic : ∃ sec, source.edit.sections[source.i]? = some sec
  pool : LocalSection source.placement source.placement.dynstrIdx
  dyn : LocalSection source.placement source.placement.dynamicIdx
  linked : source.placement.dynstrIdx = some dyn.sec.link.toNat
  refsRead : ∃ after, refs pool.sec.writeContent dyn.sec.writeContent = .ok after ∧
    after.withoutPaths = source.before.withoutPaths ∧
    MappedPathSet.paths after = #[(if opts.forceRpath then 15 else 29,some text.toUTF8)]
  mapped : PairRead src source.placement source.before text.toUTF8 opts.forceRpath
  app : WatchRead src q mapped.hdr

theorem GrowthResources.useful (h : GrowthResources src text opts q) :
    ∃ g, typedGrown src text opts q = .ok g ∧ g.placed = h.source.placement ∧
      g.parsed = h.source.pe ∧ g.before = h.source.before := by
  let s := h.source
  have first : ((s.pe.elf.dynamic.getD #[]).filter (·.isRpathish))[0]? = some s.row := by rw [s.single]; rfl
  have one : ((s.pe.elf.dynamic.getD #[]).filter (·.isRpathish)).size = 1 := by rw [s.single]; rfl
  obtain ⟨newsec,ns⟩ := h.dynamic
  obtain ⟨wp,wr⟩ := h.pool.read
  obtain ⟨dp,dr⟩ := h.dyn.read
  obtain ⟨after,observed,retain⟩ := h.refsRead
  obtain ⟨⟨_⟩,watchOK⟩ := h.app.acquire
  obtain ⟨⟨_⟩,rolesOK⟩ := h.mapped.acquire
  have route : (decide (((s.pe.elf.dynamic.getD #[]).filter (·.isRpathish)).size > 1) ||
    ((s.pe.elf.dynamic.getD #[]).filter (·.isRpathish)).any fun r =>
    r.tag != (if opts.forceRpath then DynTag.rpath else .runpath) &&
      (s.pe.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.toUTF8.size ≤ old.size)) = false := by
    simpa [s.single] using s.mode
  have link := h.linked
  dsimp only [SourceEdit.placement,SourceEdit.edit] at ns wr dr link observed retain watchOK rolesOK
  simp only [typedGrown,witness_at s.input,witness_at s.adapter,some_at s.dynamic,some_at s.stringTable,
    witness_at s.physical,demand_at _ s.populated,some_at first,demand_at _ one,demand_at _ s.differs,
    demand_at _ route,demand_at _ s.noDefs,some_at s.index,some_at s.sectionOK,witness_at s.original,
    demand_at _ s.clear,demand_at _ s.long,ok_next]
  dsimp only [s]
  simp only [some_at ns,wr,dr,demand_at _ link,witness_at observed,
    demand_at _ retain,watchOK,rolesOK,ok_next]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.GrowthResources.useful
