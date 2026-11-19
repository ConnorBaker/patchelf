import ShrinkWindowFrame
import ShrinkDescriptorRoles
import ShrinkSectionRoles
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation NameOnly.RuntimeCore SharedDocument
open SectionVersions GapInsertion TypedGapInsertion TypedGapInsertion.ContextReads SharedLoadGeometry NamedSectionTable GlibcPHTObserver

/-- Resources of the currently observed file. Its original external watch may
have been elected on a different file before insertion. -/
structure ContextInputs (before : DirectBoundary.Boundary src) (index : Nat) (watch : InsertionContext.Watch) where
  wr : Section
  gr : Section
  name : Text
  windows : WindowInputs before index watch wr gr name
  tab : Section
  strings : Section
  poolRow : Section
  cells : List Cell
  oldTab : before.image.sections.rows.filter (fun r => field r .kind == 2) = [tab]
  oldLink : before.image.sections.rows[field tab .link]? = some strings
  stride : field tab .entrySize = 24
  whole : field tab .fileSize % 24 = 0
  strKind : field strings .kind = 3
  readCellsOK : readCells src before.image.order (field strings .offset) (field strings .fileSize)
      (field tab .offset) (field tab .fileSize/24) = .ok cells
  tabClear : Clear before index (field tab .offset) ((field tab .fileSize/24)*24)
  strClear : Clear before index (field strings .offset) (field strings .fileSize)
  oldPool : before.image.sections.rows[field before.image.layout.sectionRow .link]? = some poolRow
  poolKind : field poolRow .kind ≠ 6
  dynKind : field before.image.layout.sectionRow .kind = 6
  oldCode : (before.image.sections.rows.filter codeRow).all (codeRow? src ⟨[],[]⟩ before.image.programs) = true
  sites : ∃ sym ss, PathWindowEdit.qualifiedSites src before = .ok (sym,field gr .offset,ss)
  poolSite : ∃ p, PathWindowEdit.poolSectionSite src before = .ok p
  owner : PresealWritableOwner before.image.programs before.image.layout.program.address.val
    (before.image.layout.program.fileSize.val-16) before.image.layout.program.offset.val
  pages : ∀ page ∈ [4096,16384,65536],
    let a := scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs
    PageWindowResources.resources before.image.header src.size page a
      (before.image.programs.map (PageWindowResources.row before.image.header src.size page a)) = true

/-- Intermediate consequences of reading the emitted Boundary. -/
structure Roles (before : DirectBoundary.Boundary src) (index : Nat) (after : DirectBoundary.Boundary dst) : Prop where
  order : after.image.order = before.image.order
  header : after.image.header = before.image.header
  programs : after.image.programs = updateOne before.image.programs index (resizeProgram · (before.image.layout.program.fileSize.val-16))
  rows : after.image.sections.rows = updateOne before.image.sections.rows before.image.layout.binding.index
    (resizeSection · (before.image.layout.program.fileSize.val-16))
  names : after.image.sections.names = before.image.sections.names
  root : after.image.layout.program = resizeProgram before.image.layout.program (before.image.layout.program.fileSize.val-16)
  sectionRoot : after.image.layout.sectionRow = resizeSection before.image.layout.sectionRow (before.image.layout.program.fileSize.val-16)
  binding : after.image.layout.binding.index = before.image.layout.binding.index
  pool : after.image.dynamic.pool = before.image.dynamic.pool

private theorem table_at {header : HeaderValues .elf64} (after : DirectBoundary.Boundary dst) (ho : after.image.order = order) (hh : after.image.header = header) :
    ∃ t : Table dst order header, t.rows=after.image.sections.rows ∧ t.names=after.image.sections.names := by
  subst order header
  obtain ⟨t,_,rows,names⟩ := SectionNamesTransport.source_table after
  exact ⟨t,rows,names⟩

theorem observe_same_root {before : DirectBoundary.Boundary src} (s : Source before index) (g : ContextInputs (src := src) before index watch)
    (oldRead : InsertionContext.observe src before watch = .ok old)
    (built : construct src before = .ok dst) (after : DirectBoundary.Boundary dst) (r : Roles before index after) :
    InsertionContext.observe dst after watch = .ok old := by
  obtain ⟨t,h,sz,frame,_⟩ := construct_frames before s
  obtain rfl : t=dst := Except.ok.inj (h.symm.trans built)
  have prog := (program_update before s (before.image.layout.program.fileSize.val-16)).1
  rw [←r.programs] at prog
  have sect := section_update before.image.layout.binding.index (before.image.layout.program.fileSize.val-16)
    before.image.layout.sectionSelected g.dynKind
  rw [←r.rows] at sect
  obtain ⟨table,tr,tn⟩ := table_at after r.order r.header
  obtain ⟨word,w⟩ := same_root_windows g.windows frame sz prog table (tr ▸ sect) (tn.trans r.names)
  have sites := static_sites before after frame sz g.tab g.strings g.poolRow g.gr g.name g.cells g.oldTab g.oldLink g.stride g.whole
    g.strKind g.readCellsOK g.tabClear g.strClear g.windows.gspan.clear g.windows.oldGot g.oldPool r.order
    (by rw [r.root]; rfl) (by rw [r.sectionRoot]; rfl) r.binding
    (by rw [r.sectionRoot]; rfl) r.pool
    ((sect.filter _ (fun p k => by simp [k])).trans g.oldTab)
    (sect.get g.oldLink (by rw [g.strKind]; decide)) (sect.get g.oldPool g.poolKind)
    (r.names ▸ sect.got g.windows.oldGot g.windows.gotKind)
  have counts := s.tight
  simp only [FixedRootRemoval.tightExtent,Bool.and_eq_true,beq_iff_eq] at counts
  have nonempty : before.image.dynamic.rows ≠ [] := by
    intro empty
    have tags := s.tags
    simp [empty,FixedRootRemoval.leadingPath] at tags
  have positive := List.length_pos_iff.mpr nonempty
  have bound : before.image.layout.program.fileSize.val < 2^64 := before.image.layout.program.fileSize.isLt
  have width : (resizeProgram before.image.layout.program (before.image.layout.program.fileSize.val-16)).memorySize.val =
      before.image.layout.program.fileSize.val-16 := by
    change (before.image.layout.program.fileSize.val-16) % (2^64) = _
    apply Nat.mod_eq_of_lt; omega
  obtain ⟨relro,oldR,newR,prot⟩ := source_shrink_protection oldRead prog
    (by rw [r.root]; rfl) (by rw [r.root]; rfl) (by rw [r.root]; rfl)
    (by rw [r.root]; rfl) (r.root ▸ width) (Fin.ext counts.2.symm) (by omega) g.owner
  obtain ⟨sym,ss,oldSites⟩ := g.sites
  obtain ⟨poolSym,oldSite⟩ := g.poolSite
  apply observe_join w oldRead g.windows.oldWatch g.oldCode rfl tr.symm tn.symm (sites.1.trans oldSites)
    (sites.2.trans oldSite) prot
  intro current chosen
  apply PageWindowResources.contextPages_retained oldRead oldR chosen prot
  intro page m
  exact prog.page src _ after.image before.image.header r.header rfl sz page _ (g.pages page m)
end ElfDenotation.SameRootShrink
