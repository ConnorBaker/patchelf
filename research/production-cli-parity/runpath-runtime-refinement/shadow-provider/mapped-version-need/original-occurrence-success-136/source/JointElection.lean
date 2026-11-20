import NeededRoleChange
import ProjectedGroup
import OriginalOperands
import FactorAction
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

/-- A role built from the original words can be composed with the production
    election directly. The mapped address and pool stay evidence for the reads. -/
theorem readRole_of_projected (m : MappedResult v src ws ls o)
    (strings : refStrings m.pool m.rows = .ok names)
    (req : MappedRequirements.atRows v (emit src ws) ls m.rows m.pool = .ok needs)
    (sym : MappedVersym.observeRows v (emit src ws) ls m.root m.rows m.pool = .ok symbols)
    (noDef : (m.rows.filter (·.1 == 0x6ffffffc)).isEmpty = true) :
    MappedRequirements.readRole v (emit src ws) ls o =
      .ok ⟨o,(m.root,m.rows),(m.address,m.pool),names,needs,symbols,[]⟩ := by
  have defs : MappedDefinitions.atRows v (emit src ws) ls m.rows m.pool = .ok [] := by
    simp [MappedDefinitions.atRows,noDef,pure,Except.pure]
  simp [MappedRequirements.readRole,m.dynamic,m.poolRead,strings,req,sym,defs,
    Bind.bind,Except.bind,pure,Except.pure]

theorem elect_of_two {dst : ByteArray}
    (header : view dst = .ok v) (pages : v.i386Pages dst = some ls)
    (origins : v.i386ProgramRoles dst ls = .ok [p,q])
    (linked : v.dynamicStrings dst = .ok names) (objects : objectLocations v dst = .ok locations)
    (dataRead : objectValues v dst ls locations = .ok data)
    (main : MappedRequirements.readRole v dst ls p = .ok r)
    (opened : MappedRequirements.readRole v dst ls q = .ok s) :
    MappedRequirements.elect dst = .ok (some ⟨v,ls,names,[r,s],locations,data⟩) := by
  simp [MappedRequirements.elect,header,pages,origins,objects,dataRead,linked,main,opened,
    List.mapM_cons,Bind.bind,Except.bind,pure,Except.pure]

structure Joined (src : ByteArray) (words : Words) (before : MappedRequirements.Source)
    (pairs : List Names) where
  after : MappedRequirements.Source
  read : MappedRequirements.elect (emit src words) = .ok (some after)
  action : (MappedRequirements.applyRename pairs (before.meaning []) == after.meaning []) = true
  operands : retainRuntimeRelocations src (emit src words) = .ok ()

theorem Joined.check (p : Joined src ws before pairs) :
    MappedRequirements.checkElected (some before) (emit src ws) pairs = .ok () := by
  rw [MappedRequirements.check_action before p.after p.read]
  simp [need,p.action,pure,Except.pure]

end VersionWord.Joint
