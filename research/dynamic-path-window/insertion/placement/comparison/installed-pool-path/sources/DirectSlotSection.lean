import DirectSlotWire
import SourceAssociated
import AssociatedResolveTransport
import SectionTableFrame
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction StrippedRemoval SectionVersions
theorem guarded_byte {src dst : Buffer} {before : DirectBoundary.Boundary src} (g : Available before text first next got) (range : Nat×Nat)
    (mem : range ∈ guardRanges before got.got) (frame : ∀ i, i < position before before.image.dynamic.rows.length ∨
      position before before.image.dynamic.rows.length+8 ≤ i → dst.byte i=src.byte i) (i : Nat)
    (lo : range.1 ≤ i) (hi : i < range.1+range.2) : dst.byte i=src.byte i := by
  apply frame
  rcases g.clear range mem with empty|left|right <;> omega

/-- Re-read the target section table using its own header, select SHT_DYNAMIC by kind
and follow its numeric string-table link. No source row coordinates are reader inputs. -/
def sectionOwner (file : Buffer) := do
  let (order,h) ← runtimeHeader file
  let rows ← readSections file order h
  let (d,p) ← AssociatedDynamic.resolve file rows
  return (order,d,p)

/-- Walk the file-selected section up to its own declared capacity. -/
def sectionRows (file : Buffer) := do
  let (order,d,_) ← sectionOwner file
  dynamicPrefix file order (field d.row .offset) (field d.row .fileSize/16)

theorem sectionOwner_ranges (before : DirectBoundary.Boundary src)
    (sz : dst.size=src.size)
    (head : runtimeHeader dst=.ok (before.image.order,before.image.header))
    (same : ∀ r ∈ guardRanges before got, ∀ i, r.1 ≤ i → i < r.1+r.2 → dst.byte i=src.byte i) :
    ∃ d p, sectionOwner dst=.ok (before.image.order,d,p) ∧ d.row=before.image.layout.sectionRow ∧
      p.index=field d.row .link ∧ field p.row .offset=before.image.dynamic.pool.offset ∧
      field p.row .fileSize=before.image.dynamic.pool.size := by
  obtain ⟨table,_,tableRows,_,_⟩ := source_owned_table before
  have old := table.rowsObserved
  rw [tableRows] at old
  have rows : readSections dst before.image.order before.image.header=.ok before.image.sections.rows := by
    rw [SectionTableFrame.read_table_of_growth old sz.ge]
    rw [←Except.ok.inj ((SectionTableFrame.read_table_of_growth old (Nat.le_refl _)).symm.trans old)]
    apply congrArg Except.ok
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    unfold SectionTableFrame.row
    apply congrArg (Schema.interpret _ _)
    funext j
    apply same (before.image.header.shoff.val,before.image.header.shnum.val*64)
      (by simp [guardRanges])
    · dsimp; omega
    · have width : j.val < 64 := j.isLt; dsimp; omega
  obtain ⟨d,p,_,dr,_,unique,di,_,pi,link,kind,_,off,size,positive,fit,word,first,last,pos,dp,dw,stride,entry⟩ :=
    source_associated_facts before
  have byte (i : Nat) (lo : field p.row .offset ≤ i) (hi : i < field p.row .offset+field p.row .fileSize) :
      dst.byte i=src.byte i := by
    apply same (before.image.dynamic.pool.offset,before.image.dynamic.pool.size)
      (by simp [guardRanges,DirectBoundary.protectedRanges])
    · exact off ▸ lo
    · simpa only [off,size] using hi
  have resolved := AssociatedDynamic.resolve_transport unique link rfl di pi rfl kind positive (sz ▸ fit) word
    ((byte _ (by omega) (by omega)).trans first) ((byte _ (by omega) (by omega)).trans last)
    pos (sz ▸ dp) dw stride entry
  refine ⟨d,p,?_,dr,link,off,size⟩
  simp only [sectionOwner,head,rows,resolved,Bind.bind,Except.bind,Pure.pure,Except.pure]
theorem sectionOwner_read (before : DirectBoundary.Boundary src)
    (g : Available before text first next got) (sz : dst.size=src.size)
    (head : runtimeHeader dst=.ok (before.image.order,before.image.header))
    (frame : ∀ i, i < position before before.image.dynamic.rows.length ∨
      position before before.image.dynamic.rows.length+8 ≤ i → dst.byte i=src.byte i) :
    ∃ d p, sectionOwner dst=.ok (before.image.order,d,p) ∧ d.row=before.image.layout.sectionRow ∧
      p.index=field d.row .link ∧ field p.row .offset=before.image.dynamic.pool.offset ∧
      field p.row .fileSize=before.image.dynamic.pool.size :=
  sectionOwner_ranges before sz head (fun r mem i lo hi => guarded_byte g r mem frame i lo hi)

end ElfDenotation.DirectSlot
