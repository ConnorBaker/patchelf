import RoleFacts
namespace ElfDenotation.DynamicRootSelection
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore

/-- The SAME reader follows its selected PT_DYNAMIC; the address is not an external query. -/
theorem readDynamic_selected (valid : programs.all (fun p => p.kind.val != 1 ||
      (p.fileSize.val ≤ p.memorySize.val && p.offset.val+p.fileSize.val ≤ target.size &&
        p.address.val+p.memorySize.val ≤ 2^64)) = true)
    (single : programs.filter (fun p => p.kind.val == 2) = [chosen])
    (bounded : chosen.fileSize.val ≤ chosen.memorySize.val)
    (mapped : mapExtent target programs chosen.address.val chosen.fileSize.val = .ok extent)
    (sameOffset : extent.offset = chosen.offset.val) :
    readDynamic target order programs = dynamicPrefix target order chosen.offset.val (chosen.fileSize.val/16) := by
  have fields := mapExtent_fields mapped
  rw [readDynamic,valid]
  simp only [require,↓reduceIte,Pure.pure,Except.pure,Bind.bind,Except.bind,single]
  rw [show decide (chosen.fileSize.val ≤ chosen.memorySize.val) = true from decide_eq_true bounded]
  simp only [↓reduceIte,mapped]
  rw [sameOffset]
  simp only [beq_self_eq_true,↓reduceIte,fields.2]
  rfl
end ElfDenotation.DynamicRootSelection
