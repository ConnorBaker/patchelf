import GapInsertion
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe SharedDocument NameOnly.RuntimeCore

private theorem accepted_index {pred : Nat → Bool}
    (h : i < ((List.range n).takeWhile pred).length) : pred i := by
  have pref := List.takeWhile_prefix (l := List.range n) pred
  have eq := pref.getElem h
  have yes := List.all_eq_true.mp (List.all_takeWhile (l := List.range n) (p := pred)) _
    (List.getElem_mem h)
  simpa [eq] using yes

/-- Each measured interior byte passed the same one-byte gap test as the public allocator. -/
theorem interior_free {source : Buffer} {image : Image} {rw relro : Program}
    (within : i < prefixSlack source image rw relro wi li size) :
    freeGap source image (rw.offset.val+i) 1 = true := by
  unfold prefixSlack at within
  have yes := accepted_index within
  simp only [Bool.and_eq_true] at yes
  exact yes.1.1

/-- Structural file bytes and file-backed sections named by this source image. -/
def claimedFileByte (image : Image) (point : Nat) : Prop :=
  point < 64 ∨
  (image.header.phoff.val ≤ point ∧ point < image.header.phoff.val+image.programs.length*56) ∨
  (image.header.shoff.val ≤ point ∧ point < image.header.shoff.val+image.sections.rows.length*64) ∨
  ∃ row ∈ image.sections.rows, SectionVersions.field row .kind ≠ 8 ∧
    SectionVersions.field row .offset ≤ point ∧
    point < SectionVersions.field row .offset + SectionVersions.field row .fileSize

theorem gap_excludes_claims (gap : freeGap source image off width = true)
    (claimed : claimedFileByte image point) : point < off ∨ off+width ≤ point := by
  simp only [freeGap,Bool.and_eq_true] at gap
  obtain ⟨⟨⟨⟨⟨_,_⟩,eh⟩,ph⟩,sh⟩,sections⟩ := gap
  by_contra! hit
  rcases claimed with ehit | phit | shit | ⟨row,mem,kind,begin_,end_⟩
  · exact (apart_iff.mp eh) ⟨point,by omega,by omega,by omega,by omega⟩
  · exact (apart_iff.mp ph) ⟨point,by omega,by omega,phit.1,phit.2⟩
  · exact (apart_iff.mp sh) ⟨point,by omega,by omega,shit.1,shit.2⟩
  · have test := List.all_eq_true.mp sections row mem
    simp only [Bool.or_eq_true,beq_iff_eq] at test
    exact (apart_iff.mp (test.resolve_left kind)) ⟨point,by omega,by omega,begin_,end_⟩

/-- Even the portion of the new table inside a LOAD excludes source metadata.
The file coordinates use the public allocation formula; no containing metadata LOAD is required. -/
theorem dynamic_excludes_claims {rw relro : Program}
    (bound : backing ≤ rw.offset.val)
    (fits : size-backing ≤ prefixSlack source image rw relro wi li size)
    (external : freeGap source image (rw.offset.val-backing) backing = true)
    (claimed : claimedFileByte image point) :
    point < rw.offset.val-backing ∨ rw.offset.val-backing+size ≤ point := by
  have outside := gap_excludes_claims external claimed
  by_contra! hit
  have idx : point-rw.offset.val < prefixSlack source image rw relro wi li size := by omega
  have single := gap_excludes_claims (interior_free idx) claimed
  omega

/-- Source gap checks already bound the entire constructed DYNAMIC, including
its interior suffix. No separate capacity test on the constructed file is needed. -/
theorem dynamic_fits_source {rw relro : Program}
    (bound : backing ≤ rw.offset.val)
    (fits : size-backing ≤ prefixSlack source image rw relro wi li size)
    (external : freeGap source image (rw.offset.val-backing) backing = true) :
    rw.offset.val-backing+size ≤ source.size := by
  by_cases interior : backing < size
  · have last : size-backing-1 < prefixSlack source image rw relro wi li size := by omega
    have gap := interior_free last
    simp only [freeGap,Bool.and_eq_true,decide_eq_true_eq] at gap
    have endByte := gap.1.1.1.1.1
    omega
  · simp only [freeGap,Bool.and_eq_true,decide_eq_true_eq] at external
    have endByte := external.1.1.1.1.1
    omega

end ElfDenotation.GapInsertion
