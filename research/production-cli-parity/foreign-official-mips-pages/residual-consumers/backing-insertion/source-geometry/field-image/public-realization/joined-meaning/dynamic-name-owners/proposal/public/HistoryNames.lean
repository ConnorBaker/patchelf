import PublicFile
import LegacyScrub
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth.Legacy
private theorem scopeOf {r : Nat} (off : r∉omitted) : pathStringTag r=stringRefTag r := by
  simp [omitted] at off
  apply Bool.eq_iff_iff.mpr
  simp [pathStringTag,stringRefTag,off,or_assoc]
private theorem observed {v : Except String α} (h : v=.ok x) : observe v=.ok ⟨x,h⟩ := by
  cases h; rfl

theorem namesTotal (x : WithRefs src raw page force)
    (previous : scrub x.val.o.v src=.ok x.val.b) : ∃ rights, sourceNames x.val=.ok rights := by
  cases p : preflight x.val.o.v src with
  | error e => simp [scrub,p,bind,Except.bind] at previous
  | ok plan =>
    obtain ⟨d,rs,dyn,rows,no⟩ := originalRows p
    cases dyn.symm.trans x.val.early.hd
    cases rows.symm.trans x.val.early.hr
    have scope := fun row (mem : row∈x.val.early.rows) => scopeOf (no row mem)
    have names := fourNine _ _ scope x.property
    have kept : KeptNames x.val := fun row mem p h => x.val.roots row mem p ((scope row mem).symm.trans h)
    refine ⟨(⟨_,names⟩,⟨kept⟩),?_⟩
    simp only [sourceNames,observed names,evidence,dif_pos kept,bind,Except.bind,pure,Except.pure]
end Patchelf.Research.Growth.Legacy
#print axioms Patchelf.Research.Growth.Legacy.namesTotal
