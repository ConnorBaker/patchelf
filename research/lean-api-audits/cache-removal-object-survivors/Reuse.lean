import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
namespace CacheReuse
def previous (src out : ByteArray) (old current : InitialObjectMeaning) : Except String Unit := do
  if old == current then return
  let message := "initial object data changed"
  let .ok parsed := parse src | throw message
  let .ok (some (note, some _)) := ResolutionCache.cacheOwner src parsed.elf | throw message
  let .ok (clean, _) := ResolutionCache.removeWithProgramMap src parsed.elf | throw message
  let cv ← view clean
  let tv ← view out
  need (cv.format == tv.format && cv.sht.bytes clean == tv.sht.bytes out) message
  let .ok kept := retainedNotes clean | throw message
  let .ok () := (NoteFrame.common kept).check out | throw message
  let .ok [] := tv.runtimeCacheNotes out | throw message
  let adjust := fun i => if i > note then i - 1 else i
  let linked := old.1.map fun (i, v) => (adjust i, v)
  let worlds := old.2.map fun (page, roles) =>
    (page, roles.map fun (declared, actual) => (declared.map (fun (i, v) => (adjust i, v)), actual))
  need ((linked, worlds) == current) message


theorem result (src out : ByteArray) (old now : InitialObjectMeaning) :
    previous src out old now = retainObjectValues src out old now := rfl
end CacheReuse
#print axioms CacheReuse.result
