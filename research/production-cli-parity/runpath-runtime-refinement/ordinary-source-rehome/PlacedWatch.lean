import WatchedSelection
import RehomePackageRead
namespace ElfDenotation.PackageVersions
open Growth LocalRoles RoleCore TypedGapInsertion GapInsertion DirectBoundary InsertionContext
variable {watch : Watch}
theorem public_jmprel_reelect
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch .jmprel)
    (geom : RehomeRemoval.Geometry (sourcePlacement_iff.mp h))
    (run : TypedGapInsertion.realizeFor src (some (.runpath,text)) .jmprel = .ok result) :
    ∃ b : Boundary result.val, readBoundary result.val = .ok b ∧
      WatchPolicy.jmprel.elect result.val b = .ok watch := by
  obtain ⟨_,_,b,target,_,_,_,_,_,tags,_⟩ := placed_metadata h u geom run
  rw [target]
  exact ⟨b,b.readback,(jmprel_elect_eq before b (tags 23 (by decide) (by decide))
      (tags 2 (by decide) (by decide))).trans u.elected⟩
/-- A source-only placement qualification computes a file with the same freshly elected
role, and reading both elected watches yields exactly the declared number of bytes. -/
theorem useful_jmprel_reelect
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch .jmprel)
    (geom : RehomeRemoval.Geometry (sourcePlacement_iff.mp h)) :
    ∃ result, TypedGapInsertion.realizeFor src (some (.runpath,text)) .jmprel = .ok result ∧
      ∃ b : Boundary result.val, readBoundary result.val = .ok b ∧
        WatchPolicy.jmprel.elect result.val b = .ok watch ∧
        ∃ old new, InsertionContext.observe src before watch = .ok old ∧ InsertionContext.observe result.val b watch = .ok new ∧
          new.watched = old.watched ∧ new.watched.size = watch.size := by
  obtain ⟨result,run⟩ := realize_useful h watch u
  obtain ⟨b,read,election⟩ := public_jmprel_reelect h u geom run
  obtain ⟨a,b',w,ra,rw,rb,e⟩ := result.property
  cases Except.ok.inj (ra.symm.trans before.readback)
  cases Except.ok.inj (rb.symm.trans read)
  cases Except.ok.inj (rw.symm.trans u.elected)
  exact ⟨result,run,b,read,election,e.watched⟩
end ElfDenotation.PackageVersions
