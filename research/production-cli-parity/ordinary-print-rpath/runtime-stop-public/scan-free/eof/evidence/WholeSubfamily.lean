import StopTail
namespace Patchelf.Research.StopTail
open Elf ClassView RuntimePathStop

/-- Every source certified by the whole-body profile belongs to the appended-suffix profile. -/
theorem of_whole (s : StopQualified.Resources src pe r) : Source src src pe r r :=
  ⟨s.parsed,s,s.trailer.full,ByteArray.extract_zero_size.symm,Nat.le_refl _,s.prior,s.native,
    s.notX86,s.notMips,s.reading,s.present,rfl,s.licensed,s.namedModel,rfl,rfl⟩
end Patchelf.Research.StopTail
#print axioms Patchelf.Research.StopTail.of_whole
