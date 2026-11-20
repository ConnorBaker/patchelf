import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace CacheTest
def projected (src out : ByteArray) (old current : InitialObjectMeaning) : Except String Unit := do
  if old == current then return
  let msg := "initial object data changed"
  let .ok parsed := parse src | throw msg
  let .ok (some (note,some _)) := ResolutionCache.cacheOwner src parsed.elf | throw msg
  let before ← view src
  let after ← view out
  need (before.format == after.format &&
    (before.sections.eraseIdx! note).map (·.kind) == after.sections.map (·.kind)) msg
  let .ok kept := retainedNotes src | throw msg
  let .ok () := (NoteFrame.common kept).check out | throw msg
  let .ok [] := after.runtimeCacheNotes out | throw msg
  let adjust := fun i => if i > note then i-1 else i
  let linked := old.1.map fun (i,v) => (adjust i,v)
  let worlds := old.2.map fun (page, roles) =>
    (page, roles.map fun (declared, actual) => (declared.map (fun (i, v) => (adjust i, v)), actual))
  need ((linked,worlds) == current) msg

def compare (src : ByteArray) (p : String) : IO Unit := do
  let out ← IO.FS.readBinFile p
  let old ← IO.ofExcept (initialObjects src)
  let cur ← IO.ofExcept (initialObjects out)
  let s := retainObjectValues src out old cur
  let t := projected src out old cur
  IO.println s!"{p} directEq={old==cur} current={reprStr s} projected={reprStr t}"
end CacheTest
def main (args : List String) : IO Unit := do
  let f::others := args | return
  let src ← IO.FS.readBinFile f
  for p in others do CacheTest.compare src p
