import RehomeRemovalGeometry
namespace ElfDenotation.RehomeRemoval
open Growth LocalRoles RoleCore DirectBoundary TypedGapInsertion CheckedGapInsertion

theorem emitted
    (old : Boundary src) (sourceWatch : InsertionContext.watch src old = .ok watch)
    (built : constructWithReuse true src old .runpath text = .ok dst)
    (b : Boundary dst)
    (run : TypedGapInsertion.realize src (some (.runpath,text)) = .ok r) :
    r.val = dst := by
  change realizeWith (fun before mode path => constructWithReuse true _ before mode path) src (some (.runpath,text)) = .ok r at run
  simp only [realizeWith,SharedLoadGeometry.attach_ok _ old.readback,Bind.bind,Except.bind,
    SharedLoadGeometry.attach_ok _ sourceWatch,stepWith,built,SharedLoadGeometry.attach_ok _ b.readback] at run
  cases cert : certify old b (some (.runpath,text)) watch with
  | error => simp only [cert,reduceCtorEq] at run
  | ok h => simp only [cert,Pure.pure,Except.pure,Except.ok.injEq] at run; exact (congrArg Subtype.val run).symm

theorem restoration (set : SymbolRunpathChoice.Effect src middle text)
    (del : CommonRemoval.Effect middle dst) :
    SymbolRunpathChoice.observe dst = SymbolRunpathChoice.observe src := by
  obtain ⟨rest,names,old,fresh⟩ := set
  obtain ⟨v,read,removed⟩ := del
  cases Except.ok.inj (read.symm.trans fresh)
  exact removed.trans old.symm
end ElfDenotation.RehomeRemoval
