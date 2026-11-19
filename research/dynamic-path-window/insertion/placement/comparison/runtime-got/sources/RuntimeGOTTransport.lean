import RuntimeGOT
namespace ElfDenotation.RuntimeGOT
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles.RoleCore

/-- Reader equations are an internal transformation seam; the independent
resource condition is the source-selected eight-byte file window. -/
theorem retained_present {source : Buffer}
    (headerRead : runtimeHeader target = .ok (order,h))
    (programRead : readPrograms target order h = .ok programs)
    (dynamicRead : readDynamic target order programs = .ok rows)
    (selected : selector rows 3 = .ok (some address))
    (noWrap : address+8 ≤ 2^64)
    (mapping : mapped (segments programs) address 8 = .ok offset)
    (fits : offset+8 ≤ source.size)
    (size : source.size ≤ target.size)
    (frame : ∀ i : Fin 8, target.byte (offset+i.val) = source.byte (offset+i.val)) :
    observe target = .ok ⟨order,h,programs,rows,some
      ⟨address,offset,(scalar order 8 (fun i => source.byte (offset+i.val))).val⟩⟩ := by
  have same : (fun i : Fin 8 => target.byte (offset+i.val)) =
      (fun i : Fin 8 => source.byte (offset+i.val)) := funext frame
  simpa only [same] using observe_present headerRead programRead dynamicRead selected
    noWrap mapping (fits.trans size)
end ElfDenotation.RuntimeGOT
