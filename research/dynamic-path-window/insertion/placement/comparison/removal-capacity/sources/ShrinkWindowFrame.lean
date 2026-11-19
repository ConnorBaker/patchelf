import ShrinkSectionFrame
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore SharedDocument
open SectionVersions GapInsertion TypedGapInsertion TypedGapInsertion.ContextReads SharedLoadGeometry NamedSectionTable

structure WindowInputs (before : DirectBoundary.Boundary src) (index : Nat) (watch : InsertionContext.Watch)
    (wr gr : Section) (name : Text) : Prop where
  oldWatch : before.image.sections.rows.filter (watchRow watch) = [wr]
  live : 0 < watch.size
  wspan : WindowSpan before index watch.address watch.size (field wr .offset)
  oldGot : (before.image.sections.rows.zip before.image.sections.names).filter gotName = [(gr,name)]
  gotKind : field gr .kind ≠ 6
  gspan : WindowSpan before index (field gr .address) 8 (field gr .offset)
  codes : ∀ r ∈ before.image.sections.rows.filter codeRow,
    WindowSpan before index (field r .address) (field r .fileSize) (field r .offset) ∧
    ∃ owner, before.image.programs.filter (candidate (field r .address) (field r .fileSize)) = [owner] ∧
      owner.flags.val.testBit 0 = true

theorem same_root_windows {before : DirectBoundary.Boundary src} (g : WindowInputs before index watch wr gr name)
    (frame : SpanFrame before index target) (sz : target.size = src.size) (rel : RootRows before.image.programs ps)
    (table : Table target before.image.order before.image.header) (rows : RootSections before.image.sections.rows table.rows)
    (names : table.names = before.image.sections.names) :
    ∃ word, WindowResults src target before word watch wr gr name (field gr .offset) ps table := by
  obtain ⟨w,wm,wb,ws⟩ := window_read frame rel sz g.wspan
  obtain ⟨e,em,_,es⟩ := window_read frame rel sz g.gspan
  have wrd := (frame.read sz g.gspan.clear (Nat.le_refl _) (Nat.le_refl _)).trans
    (GrowRead.readSpan_field (⟨field gr .offset⟩ : Span 8) src g.gspan.clear.1)
  refine ⟨_,(rows.filter _ (fun r h => by simp [watchRow,h])).trans g.oldWatch,g.live,
    ⟨w,wm,wb,sz ▸ g.wspan.clear.1,ws⟩,?_,rfl,⟨e,_,em,wrd,rfl,es⟩,?_⟩
  · rw [names]; exact rows.got g.oldGot g.gotKind
  · intro im h k
    apply code_reads frame rel sz im h _ g.codes
    rw [k]
    exact rows.filter _ (fun r h => by simp [codeRow,h])

end ElfDenotation.SameRootShrink
