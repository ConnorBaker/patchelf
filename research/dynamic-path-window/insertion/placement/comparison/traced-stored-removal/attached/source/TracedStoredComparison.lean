import StoredBaseline
import TracedStoredRemoval
namespace ElfDenotation.TracedPath
open Growth LocalRoles RoleCore
/-- The explicitly intersected, source-only family; no equality of applicability is assumed. -/
theorem matched (old : StoredBaseline.Useful src text) (new : Useful src text) :
    ∃ a b, StoredBaseline.run src text=.ok a ∧ run src text=.ok b ∧
      observe a.set.target=observe b.set.target ∧ observe a.removed.target=observe b.removed.target := by
  obtain ⟨a,ar,af⟩ := StoredBaseline.run_useful old
  obtain ⟨b,br,bf⟩ := run_useful new
  refine ⟨a,b,ar,br,?_,?_⟩
  · obtain ⟨x,names,oldBefore,oldAfter⟩ := a.set.effect
    obtain ⟨y,other,newBefore,newAfter⟩ := b.set.effect
    change observe src=.ok (([],x),names) at oldBefore
    change observe a.set.target=.ok (([(29,text)],x),names) at oldAfter
    have equal := Except.ok.inj (oldBefore.symm.trans newBefore)
    have xy : x=y := congrArg (fun p => p.1.2) equal
    have sameNames : names=other := congrArg Prod.snd equal
    rw [xy,sameNames] at oldAfter
    exact oldAfter.trans newAfter.symm
  · change observe a.removed.target=observe src at af
    exact af.trans bf.symm
end ElfDenotation.TracedPath
