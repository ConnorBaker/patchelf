import Patchelf.CLI.Flags

/-- Omitted invalidation preserves the previous cache operation, including its error or alternative. -/
theorem publicationWithoutRemoval (src out : ByteArray)
    (alternative : Unit → Except String ByteArray) :
    Patchelf.CLI.cacheRemovalPublication src out alternative =
      Patchelf.CLI.cachePublication src out alternative := rfl

#print axioms publicationWithoutRemoval
