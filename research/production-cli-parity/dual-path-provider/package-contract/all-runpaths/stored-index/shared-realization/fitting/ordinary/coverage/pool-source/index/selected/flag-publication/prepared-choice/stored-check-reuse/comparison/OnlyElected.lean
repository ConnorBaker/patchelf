import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView MappedPathSet
namespace OnlyElected
def storedMode (src path : ByteArray) (e : ElfFile) (force : Bool) : Option ByteArray := do
  guard (!path.isEmpty && !path.data.contains 0)
  let some roles ← (pathNameSource src).toOption | none
  if let .ok fixed := checkElected src roles roles path force src then return fixed
  guard ((FileTrailer.split src e).body == src)
  guard ((ResolutionCache.cacheOwner src e).toOption == some none &&
    (roles.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)
  let fitted : Except String ByteArray := do
    let .bytes b ← (replaceMultiplePathsBytes {forceRpath := force} src e path).mapError reprStr
      | throw "missing ordinary byte candidate"
    return b
  let out ← (chooseSet src (some roles) path force fitted).toOption
  guard ((validateBytes out).isOk)
  (PathOccurrences.check src roles path force out).toOption
end OnlyElected
