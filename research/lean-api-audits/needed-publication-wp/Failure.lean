import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace VersionWord.Joint
theorem retry_error {src raw : ByteArray} {fallback : Unit → Except String ByteArray}
    (changed : ((src[4]? == some 1 || src[5]? == some 2) && src != raw) = true)
    (source : (noRuntimeCache src.size).run src = .ok ((),ss))
    (first : (noRuntimeCache raw.size).run raw = .error reason)
    (retry : fallback () = .error later) : cachePublication src raw fallback = .error reason := by
  simp [cachePublication,changed,source,first,retry,Bind.bind,Except.bind]
  rfl
end VersionWord.Joint
#print axioms VersionWord.Joint.retry_error
