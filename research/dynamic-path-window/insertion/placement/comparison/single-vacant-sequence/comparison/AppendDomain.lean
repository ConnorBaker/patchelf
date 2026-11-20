import PackagingAppendUseful
import TailAdmission
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice RelocationNames
local instance : QueryPolicy := aarch64Names

private def of_placed (r : PlacedSequence.Ready src text) : Ready src text :=
  ⟨r.queries,r.symbols,r.data,r.captured,Or.inr ⟨r.candidate⟩⟩

theorem domain_iff : Useful src text ↔ AdaptivePackagingRunpath.Useful src text := by
  change (Nonempty (Ready src text) ∨ Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy)) ↔
    (Nonempty (PackageVersionRunpath.Ready src text) ∨ Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy)) ∨
      Nonempty (PlacedSequence.Ready src text)
  constructor
  · rintro (a|r)
    · obtain ⟨p,c,data,got,st|vac⟩ := a.some
      · obtain ⟨available,clear⟩ := st
        have eq := Except.ok.inj (p.inputRead.symm.trans c.inputRead)
        refine Or.inl (Or.inl ⟨⟨p,c,Or.inl ⟨available,?_⟩⟩⟩)
        obtain ⟨base,rest⟩ := Bool.and_eq_true_iff.mp clear
        obtain ⟨e,v⟩ := Bool.and_eq_true_iff.mp rest
        simp only [storedRanges,eq]
        apply Bool.and_eq_true_iff.mpr ⟨?_,base⟩
        simp only [PackageVersionRunpath.permits,got,e,v,Bool.and_self]
      · exact Or.inr ⟨⟨p,c,data,got,vac.some⟩⟩
    · exact Or.inl (Or.inr r)
  · rintro ((a|r)|v)
    · obtain ⟨p,c,st|fresh⟩ := a.some
      · obtain ⟨available,checked⟩ := st
        obtain ⟨both,base⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨e,v⟩ := Bool.and_eq_true_iff.mp both
        cases got : PackageVersions.captureAt src p.input with
        | error err => simp [got] at v
        | ok data =>
          simp only [got] at v
          have eq := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
          refine Or.inl ⟨⟨p,c,data,got,Or.inl ⟨available,?_⟩⟩⟩
          rw [eq]
          exact Bool.and_eq_true_iff.mpr ⟨base,Bool.and_eq_true_iff.mpr ⟨e,v⟩⟩
      · exact Or.inl ⟨of_placed (PlacedSequence.of_fixed_tail fresh.1 fresh.2).some⟩
    · exact Or.inr r
    · exact Or.inl ⟨of_placed v.some⟩
end ElfDenotation.PackagingAppend
