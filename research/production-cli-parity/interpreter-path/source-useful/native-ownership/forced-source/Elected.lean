import SourceDomain
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
set_option maxRecDepth 8192 in
theorem allOwners (src : ByteArray) : interpreterProgramReads src original newPath = #[watched src] := by
  have role : original.interpIdx = some 1 := by decide +kernel
  have sel : original.sections[1]? = some original.sections[1] := rfl
  simp only [interpreterProgramReads,programReadsIn,role,Option.bind,sel]
  with_unfolding_all rfl
#print axioms allOwners
end Patchelf.Research.TinyInterpreter
