import OrderedImports
import SplitDemandLicense
open Patchelf.Elf ClassView StoredNeeded CacheRoles CacheFitImage.TwoMode ResolutionCache.Phases
open FitRights
namespace OrderedImports
private theorem marked_pass {a : Except String Unit} (h : a=.ok ()) (k : a=.ok () → Except String α) :
    (do let ⟨(),yes⟩ ← marked a; k yes) = k h := by
  subst a
  rfl

theorem versionedBind (built : licensedBuild force producer src text dest #[file] = some p)
    (selection : sourceModePairAt (force:=force) p.val.2 p.property view' geo = .ok observedPair)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe)
    (cells : ∀ w u, (w,u) ∈ observedPair.1.worlds.zip observedPair.2.1.worlds → ∀ r t, (r,t) ∈ w.2.zip u.2 → needs r.rows ≠ #[] →
      SplitCells src (emit (FileTrailer.split src p.val.1.elf).body p.val.2.a.a.x.val)
        p.val.2.a.f.plan.words p.val.2.b.x.val observedPair.1.view r t)
    (imports : Resources src (p.val.2.a.f.plan.words++p.val.2.b.x.val) observedPair.1 observedPair.2.1) :
    let act := PathVersionNeeds.check src observedPair.1
      (emit src (p.val.2.a.f.plan.words++p.val.2.b.x.val)) observedPair.2.1
    ∃ h : act=.ok (), ∀ k : act=.ok () → Except String α,
      (do let ⟨(),yes⟩ ← marked act; k yes) = k h := by
  obtain ⟨_,left,right⟩ := callbackSplitDemands built selection held refs quiet cells
  have h := imports.check left right
  exact ⟨h,marked_pass h⟩
end OrderedImports
#print axioms OrderedImports.versionedBind
