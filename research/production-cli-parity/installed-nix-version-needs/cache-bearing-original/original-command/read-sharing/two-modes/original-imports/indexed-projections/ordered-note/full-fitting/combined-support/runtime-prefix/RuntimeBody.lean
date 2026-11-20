import RuntimePrefix
import SplitBodyBytes
open Patchelf.Elf
namespace SourceRuntime
/-- Prefix provenance follows from the actual existing split implementation. -/
theorem split (src : ByteArray) (e : ElfFile) : Prefix (FileTrailer.split src e).body src := by
  obtain ⟨size,bytes⟩ := CacheFitImage.splitBodyBytes src e
  exact Prefix.of_extract size bytes
end SourceRuntime
#print axioms SourceRuntime.split
