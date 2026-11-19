import ShrinkSpanFrame
import PageContextReadback
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedDocument SharedLoadGeometry GlibcPHTObserver
open GapInsertion TypedGapInsertion PageWindowResources

/-- Every occurrence outside PT_DYNAMIC is stationary. Its own changed extents
can affect which LOADs cover it, even though all LOAD declarations are unchanged. -/
abbrev RootRows (ps qs : List Program) :=
  List.Forall₂ (fun p q => p=q ∨ p.kind.val=2 ∧ q.kind.val=2) ps qs

theorem RootRows.filter {ps qs : List Program} (rel : RootRows ps qs) (f : Program → Bool)
    (skip : ∀ p : Program, p.kind.val = 2 → f p = false) : qs.filter f = ps.filter f := by
  induction rel with
  | nil => rfl
  | cons same rest ih =>
    rcases same with rfl|⟨a,b⟩
    · simp only [List.filter_cons,ih]
    · simp only [List.filter_cons,skip _ a,skip _ b,Bool.false_eq_true,↓reduceIte,ih]

theorem RootRows.map_eq {ps qs : List Program} (rel : RootRows ps qs) (a width : Nat) :
    mapped (segments qs) a width = mapped (segments ps) a width := by
  simp only [mapped_offsets,mappingOffsets]
  rw [rel.filter _ (fun p h => by simp [candidate,h])]

theorem RootRows.pageRows {ps qs : List Program} (rel : RootRows ps qs) (h : HeaderValues .elf64)
    (fileSize page addr : Nat) : qs.map (row h fileSize page addr) = ps.map (row h fileSize page addr) := by
  induction rel with
  | nil => rfl
  | cons step tail ih =>
    rcases step with rfl|⟨left,right⟩
    · simp only [List.map_cons,ih]
    · simp [row,isRX,loadFits,covers,left,right,ih]

theorem RootRows.page {ps : List Program} (rel : RootRows ps qs) (src target : Buffer) (im : Image)
    (h : HeaderValues .elf64) (hdr : im.header = h) (rows : im.programs = qs)
    (sameSize : target.size = src.size) (page addr : Nat)
    (admit : resources h src.size page addr (ps.map (row h src.size page addr)) = true) :
    ∃ rx, InsertionViews.pageView target im page im.programs.length = .ok (addr,rx,true) := by
  apply observe_of_resources
  rw [hdr,rows,sameSize]
  rwa [rel.pageRows]

theorem source_shrink_protection {before : DirectBoundary.Boundary src} {after : DirectBoundary.Boundary dst}
    (observed : InsertionContext.observe src before watch = .ok old)
    (rel : RootRows before.image.programs after.image.programs)
    (dynAddr : after.image.layout.program.address = before.image.layout.program.address)
    (dynOff : after.image.layout.program.offset = before.image.layout.program.offset)
    (flags : after.image.layout.program.flags = before.image.layout.program.flags)
    (size : after.image.layout.program.fileSize = after.image.layout.program.memorySize)
    (width : after.image.layout.program.memorySize.val = before.image.layout.program.fileSize.val-16)
    (tight : before.image.layout.program.fileSize = before.image.layout.program.memorySize)
    (positive : 16 < before.image.layout.program.fileSize.val)
    (owner : PresealWritableOwner before.image.programs before.image.layout.program.address.val
      (before.image.layout.program.fileSize.val-16) before.image.layout.program.offset.val) :
    ∃ r, before.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [r] ∧
      after.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [r] ∧ protectionReadback after.image.programs r := by
  obtain ⟨r,oldR,write,_,lo,hi⟩ := PageRehome.source_protection observed
  have newR := (rel.filter (fun p => p.kind.val == 0x6474e552) (by intro p h; simp [h])).trans oldR
  have writable : PresealWritableOwner after.image.programs after.image.layout.program.address.val
      after.image.layout.program.memorySize.val after.image.layout.program.offset.val := by
    rw [dynAddr,width,dynOff]
    unfold PresealWritableOwner
    rw [rel.filter _ (by intro p h; simp [h])]
    exact owner
  have covered := (RoundedCoverage.registered_coverage r.address.val (r.address.val+r.memorySize.val)
    before.image.layout.program.address.val (before.image.layout.program.fileSize.val-16)).mpr
    ⟨lo,by rw [tight]; omega⟩
  refine ⟨r,oldR,newR,_,r,after.image.layout.programSelected,newR,by rw [width]; omega,size,flags ▸ write,writable,?_,?_⟩
  · rw [dynAddr,width]; exact covered.1
  · intro page member
    rw [dynAddr,width]
    refine ⟨?_,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact covered.2.1
    · exact covered.2.2.1
    · exact covered.2.2.2
end ElfDenotation.SameRootShrink
