module
public import Patchelf.CLI.Flags
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
open MappedPathSet
namespace StoredReuse

def chooseChanged (src : ByteArray) (source : PathNameSource) (text : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray)
    (recover : Option (ByteArray → Except String ByteArray) := none) : Except String ByteArray :=
  let complete := fun out => finish src source text force out recover
  (ordinary >>= complete).orElseLazy fun _ =>
    (stored src source (if force then 15 else 29) text >>= complete).orElseLazy fun _ =>
      shortened src source text force >>= complete

def chooseSet' (src : ByteArray) (source : Option PathNameSource) (text : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray)
    (recover : Option (ByteArray → Except String ByteArray) := none) : Except String ByteArray := do
  let some s := source | ordinary
  (check src s text force src).orElseLazy fun _ => chooseChanged src s text force ordinary recover

def storedMode' (src path : ByteArray) (e : ElfFile) (force : Bool) : Option ByteArray := do
  guard (!path.isEmpty && !path.data.contains 0)
  let some roles ← (pathNameSource src).toOption | none
  if let .ok fixed := check src roles path force src then return fixed
  guard ((FileTrailer.split src e).body == src)
  guard ((ResolutionCache.cacheOwner src e).toOption == some none &&
    (roles.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)
  let fitted : Except String ByteArray := do
    let .bytes b ← (replaceMultiplePathsBytes {forceRpath := force} src e path).mapError reprStr
      | throw "missing ordinary byte candidate"
    return b
  let out ← (chooseChanged src roles path force fitted).toOption
  guard ((validateBytes out).isOk)
  if PathOccurrences.multiple roles then (PathOccurrences.check src roles path force out).toOption else some out

theorem chooseSet_eq (src source text force ordinary recover) :
    chooseSet src source text force ordinary recover = chooseSet' src source text force ordinary recover := by
  cases source with
  | none => rfl
  | some s =>
    cases hi : check src s text force src with
    | ok v => simp only [chooseSet, chooseSet', hi, Except.orElseLazy, pure, Except.pure] <;> rfl
    | error _ =>
      cases ho : ordinary >>= fun out => finish src s text force out recover with
      | ok v => simp only [chooseSet, chooseSet', chooseChanged, hi, ho, Except.orElseLazy, pure, Except.pure] <;> rfl
      | error _ =>
        cases hs : stored src s (if force then 15 else 29) text >>= fun out => finish src s text force out recover <;>
          simp only [chooseSet, chooseSet', chooseChanged, hi, ho, hs, Except.orElseLazy, pure, Except.pure] <;> rfl

end StoredReuse
