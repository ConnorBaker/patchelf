module
public import Patchelf.CLI.Flags
public import Certified
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView MappedPathSet
namespace Certified

def storedMode (src path : ByteArray) (e : ElfFile) (force : Bool) : Option ByteArray := do
  guard (!path.isEmpty && !path.data.contains 0)
  let some roles ← (pathNameSource src).toOption | none
  if (accepted src roles roles path force src).isOk then return src
  guard ((FileTrailer.split src e).body == src)
  guard ((ResolutionCache.cacheOwner src e).toOption == some none &&
    (roles.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)
  let fitted : Except String ByteArray := do
    let .bytes b ← (replaceMultiplePathsBytes {forceRpath := force} src e path).mapError reprStr
      | throw "missing ordinary byte candidate"
    return b
  let out ← (remaining src roles path force fitted).toOption
  guard ((validateBytes out.val).isOk)
  guard (!PathOccurrences.multiple roles || (PathOccurrences.check src roles path force out.val).isOk)
  return out.val

end Certified
