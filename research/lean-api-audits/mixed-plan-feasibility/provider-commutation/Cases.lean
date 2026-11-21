import ProviderCommute
open Patchelf.Elf.ClassView Patchelf.Elf.ClassView.ProviderCommute
private def a := "a".toUTF8
private def b := "b".toUTF8
private def c := "c".toUTF8
private def ps := [(a,b),(a,c),(c,a)]
private def original : StringRefs := #[(1,a),(29,b),(0x7ffffffd,a),(1,c),(15,c)]
private def middle : StringRefs := #[(29,c),(1,a),(0x7ffffffd,a),(1,c)]
private def renamed := providerRows ps middle
private def counted : ByteArray := ⟨#[99,0,255]⟩
#guard renamed == #[(29,c),(1,c),(0x7ffffffd,a),(1,a)]
#guard (checkPathRoleRequest [original] [renamed] (some (29,counted)) ps).isOk
#guard !(checkPathRoleRequest [original,original] [renamed] (some (29,counted)) ps).isOk
#guard !(checkPathRoleRequest [original] [renamed] none ps).isOk
-- Moving a path across NEEDED preserves both ordered projections but changes the raw role.
private def swapped : StringRefs := #[(1,c),(29,c),(0x7ffffffd,a),(1,a)]
#guard renamed != swapped && observePathRole renamed == observePathRole swapped
#guard (checkPathRoleRequest [original] [swapped] (some (29,counted)) ps).isOk
private def bare : StringRefs := #[(1,a)]
#guard (checkPathRoleRequest [bare] [providerRows ps bare] (some (29,{})) ps).isOk
#guard !(checkPathRoleRequest [bare] [providerRows ps bare] (some (29,⟨#[0,255]⟩)) ps).isOk
#guard (checkPathRoleRequest [bare] [#[(1,c),(29,{})]] (some (29,⟨#[0,255]⟩)) ps).isOk
#print axioms Patchelf.Elf.ClassView.ProviderCommute.grouped
