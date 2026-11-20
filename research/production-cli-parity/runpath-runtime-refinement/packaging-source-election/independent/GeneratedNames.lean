import TypedRuntimeRoles
open ElfDenotation.TypedRelocations
open ElfDenotation.TypedRelocations.RuntimeRoles
#check RuntimeRoles.headerProfile
#check RuntimeRoles.Range.mk
#check RuntimeRoles.Extent
#check RuntimeRoles.Extent.mk
#check RuntimeRoles.Extent.casesOn
#check RuntimeRoles.Extent.offset
#check RuntimeRoles.dynamicPrefix.eq_2
#check Extent.mk
#check ElfDenotation.NameOnly.RuntimeCore.Extent.mk
#check ElfDenotation.NameOnly.RuntimeCore.dynamicPrefix.eq_2
example (span : RuntimeRoles.Extent bytes programs) : Nat := span.offset
example (span : RuntimeRoles.Extent bytes programs) :=
  match span with
  | ⟨address,file,width,_,_,_⟩ => (address,file,width)
