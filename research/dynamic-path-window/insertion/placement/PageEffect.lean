import CheckedGapInsertion
import RoleFacts
import WPSuccess
import PageRehome

set_option experimental.vcgen true
namespace ElfDenotation.PageRehome
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore CheckedGapInsertion Std.WP Lean.Order

private theorem meaning_context {before : DirectBoundary.Boundary src} {watch : InsertionContext.Watch}
    {v : {v : View // v.ordered = entries before.image ∧ GNURoleQuery.Answers before.hash (GNURoleQuery.roles before.image) v.gnu}}
    (observed : meaning before watch = .ok v) :
    InsertionContext.observe src before watch = .ok v.val.context := by
  have spec : Triple (meaning before watch) True
      (fun r => InsertionContext.observe src before watch = .ok r.val.context) (fun _ => True) := by
    vcgen [meaning]
    assumption
  exact spec.post_of_ok trivial observed

theorem retained_context {before : DirectBoundary.Boundary src} {after : DirectBoundary.Boundary dst}
    (effect : Effect before after request watch) :
    InsertionContext.observe src before watch = InsertionContext.observe dst after watch := by
  obtain ⟨old,new,readOld,readNew,eq⟩ := effect
  rw [meaning_context readOld, meaning_context readNew, eq]
  rfl

/-- Accepted meanings validate each file's own active section declarations and
the natural alignment of its selected ELF64 DYNAMIC array. -/
theorem effect_aligned {before : DirectBoundary.Boundary src} {after : DirectBoundary.Boundary dst}
    (effect : Effect before after request watch) :
    alignedImage before.image = true ∧ alignedImage after.image = true := by
  have sound {b : Buffer} (doc : DirectBoundary.Boundary b) :
      Triple (meaning doc watch) True (fun _ => alignedImage doc.image = true) (fun _ => True) := by
    vcgen [meaning, require]
    assumption
  obtain ⟨old,new,hOld,hNew,_⟩ := effect
  exact ⟨(sound before).post_of_ok trivial hOld, (sound after).post_of_ok trivial hNew⟩

private def starts (c : InsertionContext.Observation) :=
  c.pages.map fun row => (row.1,row.2.2.1)

private theorem observed_starts (observed : InsertionContext.observe file doc watch = .ok c) :
    ∃ r, doc.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [r] ∧
      starts c = [4096,16384,65536].map (fun p => (p,GlibcPHTObserver.down p r.address.val)) := by
  have spec : Triple (InsertionContext.observe file doc watch) True (fun c =>
      ∃ r, doc.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [r] ∧
        starts c = [4096,16384,65536].map (fun p => (p,GlibcPHTObserver.down p r.address.val))) (fun _ => True) := by
    vcgen [InsertionContext.observe]
    rename_i pageReads
    refine ⟨_, by assumption, ?_⟩
    have rel := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp pageReads)
    apply List.ext_getElem
    · simpa only [starts, List.length_map] using rel.1.symm
    · intro i hi hj
      simp only [starts, List.length_map] at hi hj
      have step := rel.2 i hj hi
      simp only [List.get_eq_getElem, Bind.bind, Except.bind] at step
      simp only [starts, List.getElem_map]
      repeat' split at step
      all_goals first | contradiction | (exact (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => (r.1,r.2.2.1)) (Except.ok.inj step)).symm)
  exact spec.post_of_ok trivial observed

/-- A public certificate for a backward RELRO move entails this arithmetic bound
for every elected page size, as read through the two actual ELF interpreters. -/
theorem effect_bounds_extension {before : DirectBoundary.Boundary src} {after : DirectBoundary.Boundary dst}
    (effect : Effect before after request watch)
    (oldRoot : before.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [old])
    (newRoot : after.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [new])
    (moved : new.address.val = old.address.val - amount) (room : amount ≤ old.address.val)
    (member : page ∈ [4096,16384,65536]) : amount ≤ old.address.val % page := by
  obtain ⟨v,w,srcRead,dstRead,same⟩ := effect
  obtain ⟨r,hr,readBefore⟩ := observed_starts (meaning_context srcRead)
  obtain ⟨s,hs,readAfter⟩ := observed_starts (meaning_context dstRead)
  rw [oldRoot] at hr
  rw [newRoot] at hs
  cases List.cons.inj hr |>.1
  cases List.cons.inj hs |>.1
  rw [same] at readAfter
  change starts v.val.context = _ at readAfter
  have maps := readAfter.symm.trans readBefore
  have item := List.map_inj_left.mp maps page member
  have positive : ∀ p ∈ ([4096,16384,65536] : List Nat), 0 < p := by simp
  apply (same_start_iff (positive page member) room).1
  rw [← moved]
  exact congrArg Prod.snd item

end ElfDenotation.PageRehome
