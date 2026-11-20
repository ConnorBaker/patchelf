import TypedRuntimeRoles
namespace ElfDenotation.RelocationNames
open TypedRelocations
/-- A source-supported observation policy; it does not execute relocations. -/
class QueryPolicy where
  supported : Row .rela → Bool
  queries : Row .rela → Bool

@[instance_reducible] def allEncoded : QueryPolicy := ⟨fun _ => true,fun _ => true⟩
/-- ABI value-equation name inputs only: both ABI NONE spellings and RELATIVE query no name.
This is not glibc phase-dependent VERSYM access or supported-dispatch acceptance.
TLS/COPY/IFUNC/auth/unlisted types are excluded. -/
@[instance_reducible] def aarch64Names : QueryPolicy :=
  ⟨fun r => [0,256,257,1025,1026,1027].contains r.typeCode.toNat,
   fun r => [257,1025,1026].contains r.typeCode.toNat⟩
end ElfDenotation.RelocationNames
