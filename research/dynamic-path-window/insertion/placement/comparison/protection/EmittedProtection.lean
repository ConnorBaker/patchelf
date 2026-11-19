import PlacementProtection
import RelroSelection
import GapExpectedPrograms

namespace ElfDenotation.PageRehome
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapInsertion

/-- The target reader selects its own RELRO. Its interval covers the chosen DYNAMIC
range; the finest source residue decides whether all three observed bounds agree. -/
theorem emitted_protection
    (c : PlacementConditions true source doc mode path rx rw relro dyn ri wi li di sym got ss ps)
    (sourceRead : InsertionContext.observe source doc watch = .ok observation) :
    let fields := sourceFields true source doc mode path rx rw relro ri wi li di sym got ss ps
    let e := sourceBacking true source doc mode path rw relro wi li
    let s := rw.address.val
    let width := requestedDynamicSize doc mode path
    let wanted := {relro with
      address := GapExpectedPrograms.word (relro.address.val-e)
      memorySize := GapExpectedPrograms.word (relro.memorySize.val+e)}
    keepsBytes source doc.image.order fields 0 64 = true →
    List.Forall₂ (fun item actual => actual.kind = item.1.kind) doc.image.programs.zipIdx
      (scalarProgramRows source doc.image.order doc.image.header fields) →
    ProgramColumnsCompatible source doc.image.order (doc.image.header.phoff.val+li*56) fields
      (fun col => !(col == 3 || col == 6)) wanted →
    let programs := scalarProgramRows source doc.image.order doc.image.header fields
    ∃ target r, constructWithReuse true source doc mode path = .ok target ∧
      runtimeHeader target = .ok (doc.image.order,doc.image.header) ∧
      readPrograms target doc.image.order doc.image.header = .ok programs ∧
      programs.filter (fun p => p.kind.val == 0x6474e552) = [r] ∧
      (r.address.val ≤ s-e ∧ s-e+width ≤ r.address.val+r.memorySize.val) ∧
      (∀ p ∈ [4096,16384,65536], RoundedCoverage.covered p r.address.val
        (r.address.val+r.memorySize.val) (s-e) width) ∧
      ((∀ p ∈ [4096,16384,65536], (GlibcPHTObserver.down p r.address.val,
        GlibcPHTObserver.down p (r.address.val+r.memorySize.val)) =
        (GlibcPHTObserver.down p relro.address.val,
        GlibcPHTObserver.down p (relro.address.val+relro.memorySize.val))) ↔ e ≤ s%4096) := by
  intro fields e s width wanted kept kinds cols programs
  obtain ⟨target,built,_,header,rows⟩ := construct_programs c kept
  obtain ⟨r,selected,columns⟩ := scalar_kind_selected doc fields relro wanted li 0x6474e552
    (fun col => !(col == 3 || col == 6)) c.relroSelected kinds cols
  have address : r.address = wanted.address := (columns.2.2.2.1 (by decide)).symm
  have memory : r.memorySize = wanted.memorySize := (columns.2.2.2.2.2.2.1 (by decide)).symm
  have aff := c.affine
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at aff
  have startEq : relro.address.val = s := aff.1.2
  have room : e ≤ s := aff.1.1.1.1.2
  have addressFits : relro.address.val-e < 256^8 := lt_of_le_of_lt (Nat.sub_le ..) relro.address.isLt
  have sizeFits : relro.memorySize.val+e < 256^8 :=
    (c.scalarResources (doc.image.header.phoff.val+56*li+40,relro.memorySize.val+e)
      (by simp [patchesWithBacking,e])).1
  have rStart : r.address.val = s-e := by
    rw [address]; exact (GapExpectedPrograms.word_val _ addressFits).trans (by rw [startEq])
  have rSize : r.memorySize.val = relro.memorySize.val+e := by
    rw [memory]; exact GapExpectedPrograms.word_val _ sizeFits
  refine ⟨target,r,built,header,rows,selected,?_⟩
  rw [rStart,rSize,startEq]
  have coverage := source_covers_chosen_table c sourceRead
  change tableCovered s relro.memorySize.val width e at coverage
  exact ⟨coverage.1, by simpa using coverage.2, same_protection_coordinates room⟩
end ElfDenotation.PageRehome
