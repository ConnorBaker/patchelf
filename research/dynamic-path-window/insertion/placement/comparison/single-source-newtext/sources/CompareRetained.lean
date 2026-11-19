import SingleSourceRetained
import CompareAccepted
import SourceRetainedNewText
namespace ElfDenotation.SingleSourceRetained
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat RuntimeTrailingRemoval

theorem gate_exact (source : Buffer) (text : RoleCore.Text) :
    admit source text = SourceRetainedNewText.admit source text := rfl

theorem accepted_bytes (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : SingleSourceNewText.Resources source order h payload owner text last) :
    set source text = SourceRetainedNewText.set source text := by
  have same : SingleSourceNewText.set source text =
      .ok (SingleSourceNewText.realize head ps decoded selected g).target := by
    rw [SingleSourceNewText.set,SingleSourceNewText.run_realize head ps decoded selected g]
    rfl
  rw [set,SourceRetainedNewText.set,gate_exact,same,
    SingleSourceNewText.original_bytes head ps decoded selected g]
end ElfDenotation.SingleSourceRetained
