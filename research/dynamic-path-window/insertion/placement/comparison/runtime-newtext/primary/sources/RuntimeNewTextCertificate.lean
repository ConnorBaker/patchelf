import RuntimeNewTextSuccess
namespace ElfDenotation.RuntimeNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def certified (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last) :
    {target : Buffer // set source text = .ok target ∧
      runtime target = .ok ⟨payload.rows++[RuntimeSlot.pathRow ⟨poolIndex payload.pool text,g.index⟩],
        payload.pool,payload.entries++[⟨RuntimeSlot.pathRow ⟨poolIndex payload.pool text,g.index⟩,some text⟩]⟩} :=
  match built : set source text with
  | .error _ => False.elim (by
      obtain ⟨target,success,_,_⟩ := useful head ps decoded selected g
      rw [built] at success
      cases success)
  | .ok target => ⟨target,rfl,by
      obtain ⟨other,success,_,effect⟩ := useful head ps decoded selected g
      have same := Except.ok.inj (built.symm.trans success)
      simpa only [same] using effect⟩
end ElfDenotation.RuntimeNewText
