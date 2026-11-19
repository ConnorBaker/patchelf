import OldContextWindows
import ProtectionReadback
import PageContextReadback
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec NameOnly.RuntimeCore SectionVersions SharedDocument
open GapInsertion

/-- Assemble the successful component observations into the existing executable observer.
The target PHT, SHT, symbols and page-loop equations are internal decoder transport
results. At the outer public boundary they are derived from their source resources. -/
theorem observe_join {after : DirectBoundary.Boundary dst}
    (out : WindowResults src dst before root watch wr gr name got ps table)
    (sourceRead : InsertionContext.observe src before watch = .ok old)
    (oldWatch : before.image.sections.rows.filter (watchRow watch) = [wr])
    (oldCode : (before.image.sections.rows.filter codeRow).all
      (codeRow? src ⟨[],[]⟩ before.image.programs) = true)
    (programs : after.image.programs = ps) (sections : after.image.sections.rows = table.rows)
    (names : after.image.sections.names = table.names)
    (sites : PathWindowEdit.qualifiedSites dst after = .ok (sym,got,ss))
    (pool : PathWindowEdit.poolSectionSite dst after = .ok poolSym)
    (protection : protectionReadback ps oldRelro)
    (pages : ∀ r, ps.filter (fun p => p.kind.val == 0x6474e552) = [r] →
      PageWindowResources.contextPages dst after.image r = .ok old.pages) :
    InsertionContext.observe dst after watch = .ok old := by
  subst ps
  obtain ⟨⟨e,read,oldWatchBytes⟩,code⟩ := out.retained sourceRead oldWatch oldCode
  obtain ⟨f,fr,_,bound,agree⟩ := out.watchReads
  obtain rfl : f=e := Except.ok.inj (fr.symm.trans read)
  obtain ⟨g,raw,grd,_,_,gbytes⟩ := out.gotReads
  obtain ⟨d,r,dyn,relro,positive,fileSize,dynamicWrite,⟨owner,own,write,mem,origin⟩,nominal,_⟩ := protection
  obtain rfl : d = after.image.layout.program :=
    (List.cons.inj (dyn.symm.trans after.image.layout.programSelected)).1
  have page := pages r relro
  have codeOK := code after.image rfl sections
  have watchSelect := out.watchSelected
  have gotSelect := out.gotSelected
  rw [←sections] at watchSelect
  rw [←sections,←names] at gotSelect
  unfold watchRow at watchSelect
  unfold gotName at gotSelect
  have nonempty := out.watchLive
  unfold PageWindowResources.contextPages at page
  have wireWatch := agree.symm.trans oldWatchBytes
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, require] at page
  simp only [InsertionContext.observe, watchSelect, gotSelect, sites, pool, fr, grd, codeOK,
    own, relro, Bind.bind, Except.bind, Pure.pure, Except.pure, require,
    nonempty, bound, agree, gbytes, positive, fileSize, dynamicWrite, write, mem, origin,
    nominal.1, nominal.2, ↓reduceIte, decide_true, beq_self_eq_true, Bool.and_self]
  rw [page]
  change Except.ok ⟨_,old.code,old.pages⟩ = Except.ok old
  rw [wireWatch]

end ElfDenotation.TypedGapInsertion.ContextReads
