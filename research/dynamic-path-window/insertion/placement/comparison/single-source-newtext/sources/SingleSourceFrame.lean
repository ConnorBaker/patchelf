import SingleSourceNewText
namespace ElfDenotation.SingleSourceNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat RuntimeTrailingRemoval

theorem writes_frame (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last)
    (i : Nat) (textOutside : i < textPosition payload.pool text ∨
      textPosition payload.pool text + text.val.length + 1 ≤ i)
    (rowOutside : i < owner.offset.val+payload.rows.length*16 ∨
      owner.offset.val+payload.rows.length*16+16 ≤ i) :
    (realize head ps decoded selected g).target.size = source.size ∧
    (realize head ps decoded selected g).target.byte i = source.byte i :=
  ⟨rfl,(RuntimeSlot.frame i rowOutside).trans (RuntimePoolText.write_frame i textOutside)⟩
end ElfDenotation.SingleSourceNewText
