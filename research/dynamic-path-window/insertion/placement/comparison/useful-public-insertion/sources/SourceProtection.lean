import PageEffect
import RoleFacts
import WPSuccess
import GapSourceGeometry
namespace ElfDenotation.PageRehome
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore Std.WP Lean.Order
set_option experimental.vcgen true

theorem source_protection (observed : InsertionContext.observe file doc watch = .ok observation) :
    let dyn := doc.image.layout.program
    ∃ relro, doc.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [relro] ∧
      dyn.flags.val.testBit 1 = true ∧ 0 < dyn.memorySize.val ∧ relro.address.val ≤ dyn.address.val ∧
      dyn.address.val + dyn.memorySize.val ≤
        (relro.address.val + relro.memorySize.val) / 65536 * 65536 := by
  dsimp only
  apply Triple.post_of_ok (E := fun _ => True) _ trivial observed
  vcgen [InsertionContext.observe, List.mapM, List.mapM.loop, require]
  refine ⟨_,by assumption,?_,?_,?_,?_⟩
  all_goals grind

private theorem unindex_selector {ps : List Program} {test : Program → Bool}
    (selected : ps.zipIdx.filter (fun (p,_) => test p) = [(row,i)]) :
    ps.filter test = [row] := by
  rw [← List.zipIdx_map_fst 0 ps, List.filter_map]
  exact congrArg (List.map Prod.fst) selected

open GapInsertion in
theorem placement_source_protection
    (c : PlacementConditions true source doc mode path rx rw relro dyn ri wi li di sym got ss ps)
    (observed : InsertionContext.observe source doc watch = .ok observation) :
    0 < dyn.memorySize.val ∧ rw.address.val ≤ dyn.address.val ∧
      dyn.address.val + dyn.memorySize.val ≤
        (relro.address.val + relro.memorySize.val) / 65536 * 65536 := by
  obtain ⟨r,hr,_,pos,lo,hi⟩ := source_protection observed
  have hr' := unindex_selector (test := fun p => p.kind.val == 0x6474e552) c.relroSelected
  have hd := unindex_selector (test := fun p => p.kind.val == 2) c.dynamicSelected
  have sameR := (List.cons.inj (hr.symm.trans hr')).1
  have sameD := (List.cons.inj (doc.image.layout.programSelected.symm.trans hd)).1
  have aff := c.affine
  simp only [Bool.and_eq_true,beq_iff_eq] at aff
  rw [sameD] at pos
  rw [sameR,sameD] at lo hi
  exact ⟨pos,by omega,hi⟩

end ElfDenotation.PageRehome
