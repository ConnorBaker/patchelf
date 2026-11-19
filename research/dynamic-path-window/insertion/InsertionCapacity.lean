import InsertionViews
import TightInsertionObstruction
import ProgramBytePrefix
import OrderedDynamicDecode
namespace ElfDenotation.InsertionViews
open Growth Growth.FormatSpec NameOnly.RuntimeCore DirectBoundary ObservedRemoval

private theorem pageView_coherent (file : Buffer) (im : SharedDocument.Image)
    (seen : pageView file im page n = .ok (address,rx,true)) :
    coherent file im.header.phoff.val address n rx = true := by
  unfold pageView at seen
  cases a : projection file im page with
  | error e => simp [a,Bind.bind,Except.bind] at seen
  | ok actual =>
    cases h : GlibcPHTObserver.image page 0 im with
    | error e => simp [a,h,Bind.bind,Except.bind] at seen
    | ok link =>
      simp only [a,h,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl,yes⟩ := seen
      exact yes

/-- Equal elected RX bytes and PHT address cannot coexist with this insertion
when the PHT is actually visible there. Its physical placement and count are free. -/
theorem insertion_excludes_shared_page (old : Boundary src) (new : Boundary dst)
    (sameOrder : new.image.order = old.image.order)
    (leading : old.image.programs.take 3 = [first,second,owner])
    (firstKind : first.kind.val ≠ 2) (secondKind : second.kind.val ≠ 2)
    (ownerKind : owner.kind.val = 2)
    (tight : owner.fileSize.val = (old.image.dynamic.rows.length+1)*16)
    (grew : old.image.dynamic.rows.length+1 ≤ new.image.dynamic.rows.length)
    (oldSeen : pageView src old.image page (min 3 new.image.programs.length) = .ok (address,rx,true))
    (newSeen : pageView dst new.image page (min 3 new.image.programs.length) = .ok (address,rx,true)) : False := by
  have left := pageView_coherent src old.image oldSeen
  have right := pageView_coherent dst new.image newSeen
  have enough : 3 ≤ old.image.programs.length := by
    have h := congrArg List.length leading
    simp only [List.length_take,List.length_cons,List.length_nil] at h
    omega
  have targetRead := new.programsRead
  rw [sameOrder] at targetRead
  have leadingTarget := ProgramBytePrefix.programs_truncated_prefix old.programsRead targetRead enough (fun j hj =>
    prefix_agreement rx left right (by simpa only [Nat.mul_comm] using hj))
  rw [leading] at leadingTarget
  exact TightInsertionObstruction.no_spare_insertion first second owner firstKind secondKind ownerKind
    leadingTarget tight grew (SharedDynamicFormat.decode_sound SharedDocument.dynamicOwners (OrderedDynamicDecode.source_dynamic new)).1
end ElfDenotation.InsertionViews
