import TypedPageReadback
import TypedProtectionReadback
namespace ElfDenotation.PageWindowResources
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedDocument DirectBoundary GlibcPHTObserver
open Std.WP Lean.Order

def contextPages (file : Buffer) (im : Image) (relro : Program) : Except String (List (Nat × Nat × Nat × Nat)) :=
  let d := im.layout.program
  let lo := relro.address.val
  let hi := lo + relro.memorySize.val
  [4096,16384,65536].mapM fun page => do
    let start := lo/page*page
    let stop := hi/page*page
    require (start ≤ d.address.val && d.address.val+d.memorySize.val ≤ stop) "DYNAMIC outside rounded RELRO"
    let (pht,_,coherent) ← InsertionViews.pageView file im page im.programs.length
    require coherent "PHT bytes disagree with selected RX memory"
    return (page,pht,start,stop)

set_option experimental.vcgen true in
private theorem pages_of_observe (observed : InsertionContext.observe file doc watch = .ok obs)
    (selectR : doc.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [relro])
    : contextPages file doc.image relro = .ok obs.pages := by
  apply Triple.post_of_ok (E := fun _ => True) _ trivial observed
  vcgen [InsertionContext.observe, require]
  rename_i r selected nominal returned
  have same := (List.cons.inj (selected.symm.trans selectR)).1
  subst r
  exact returned

set_option experimental.vcgen true in
private theorem read_address (observed : InsertionViews.pageView file im page rows = .ok value) :
    value.1 = scan page im.header.phoff.val im.header.phnum.val im.programs := by
  apply Triple.post_of_ok (E := fun _ => True) _ trivial observed
  vcgen [InsertionViews.pageView,GlibcPHTObserver.image,GlibcPHTObserver.observe]
  simp

/-- The final registered page list returned by the executable retained observer.
Each PHT read elects its own RX mapping within its own file. -/
theorem contextPages_retained
    (observed : InsertionContext.observe source before watch = .ok old)
    (oldR : before.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [relro])
    (newR : im.programs.filter (fun p => p.kind.val == 0x6474e552) = [current])
    (prot : GapInsertion.protectionReadback im.programs relro)
    (views : ∀ page ∈ [4096,16384,65536], ∃ newRX,
      InsertionViews.pageView target im page im.programs.length = .ok
        (scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs,newRX,true)) :
    contextPages target im current = .ok old.pages := by
  obtain ⟨d,r,ds,rs,_,_,_,_,_,coords⟩ := prot
  have ed := (List.cons.inj (ds.symm.trans im.layout.programSelected)).1
  have er := (List.cons.inj (rs.symm.trans newR)).1
  subst d r
  have sourceRead := pages_of_observe observed oldR
  unfold contextPages at sourceRead ⊢
  apply List.mapM_eq_ok_iff_forall₂.mpr
  have oldReads := List.mapM_eq_ok_iff_forall₂.mp sourceRead
  apply List.forall₂_iff_get.mpr
  refine ⟨oldReads.length_eq,?_⟩
  intro i hi hj
  have member := List.getElem_mem hi
  obtain ⟨newRX,readNew⟩ := views _ member
  obtain ⟨covered,coordinates⟩ := coords _ member
  have lc := congrArg Prod.fst coordinates
  have hc := congrArg Prod.snd coordinates
  simp only [down] at lc hc
  obtain ⟨low,high⟩ := covered
  have eq := oldReads.get hi hj
  simp only [List.get_eq_getElem] at eq ⊢
  let page := [4096,16384,65536][i]
  cases readOld : InsertionViews.pageView source before.image page before.image.programs.length with
  | error msg =>
    simp only [page] at readOld
    simp only [readOld,require,Bind.bind,Except.bind] at eq
    split at eq <;> contradiction
  | ok value =>
    obtain ⟨a,oldRX,coherent⟩ := value
    have chosen := read_address readOld
    simp only [page] at readOld chosen
    simp only [readOld,require,Bind.bind,Except.bind,Pure.pure,Except.pure] at eq
    split at eq
    · contradiction
    · cases coherent
      · contradiction
      · simp only [ite_true] at eq
        simp only [readNew,require,low,high,decide_true,Bool.and_self,ite_true,
          Bind.bind,Except.bind,Pure.pure,Except.pure]
        rw [lc,hc,← chosen]
        exact eq
end ElfDenotation.PageWindowResources
