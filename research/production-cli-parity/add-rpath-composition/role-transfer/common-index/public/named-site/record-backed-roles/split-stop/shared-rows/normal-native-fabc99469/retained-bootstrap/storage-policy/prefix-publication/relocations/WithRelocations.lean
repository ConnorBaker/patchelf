import PrefixOriginal
import PrefixRelocations
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot
namespace PrefixAdd
def retainedFile (o : Original src arg dest name) := do
  let ⟨safe⟩ ← relocations o.q
  return PLift.up (fun final valid parsed rpath runpath names => o.run final valid parsed rpath runpath names safe)
end PrefixAdd
