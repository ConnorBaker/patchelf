import Editor.SearchPath
import Std.Data.TreeMap

namespace Editor.ResolutionSearch

private inductive Test | readable | searchableDirectory | existsPath

@[extern "editor_path_test"]
private opaque testPath (nulTerminated : @& ByteArray) (test : Test) : BaseIO Bool

def readableFile (path : ByteArray) : IO Bool := testPath (path.push 0) .readable

def searchHint (dir : ByteArray) : IO Bool := do
  if dir[0]? != some 47 || dir.data.contains 36 then return true
  if !(← testPath (dir.push 0) .searchableDirectory) then return true
  testPath ((dir ++ "/glibc-hwcaps".toUTF8).push 0) .existsPath

/-- Each directory contributes its evidence to every searched NEEDED occurrence.
    The descriptor orders the resulting keys lexicographically by unsigned byte. -/
def resolve [Monad m] (hint readable : ByteArray → m Bool) (names : List (Nat × ByteArray))
    (trace : Option (ByteArray → m Unit) := none) : m (Except String ByteArray) := do
  let needed := names.filterMap fun (tag, lib) => if tag == 1 then some lib else none
  let path := (names.findRev? (·.1 == 29)).orElse fun _ => names.findRev? (·.1 == 15)
  let dirs := SearchPath.components (path.map Prod.snd |>.getD .empty) true
  if needed.isEmpty || dirs.isEmpty then return .error "no DT_NEEDED entries or run path to resolve"
  let searched := needed.filter fun lib => !lib.data.contains 47
  let cache ← dirs.foldlM (init := (∅ : Std.TreeMap (Array UInt8) ByteArray)) fun cache dir => do
    let deferred ← hint dir
    searched.foldlM (init := cache) fun cache lib => do
      let store entry := cache.alter lib.data fun prior => some (prior.elim entry (fun old => old.push 58 ++ entry))
      if deferred then return store ("?".toUTF8 ++ dir)
      let file := dir.push 47 ++ lib
      if ← readable file then return store ("=".toUTF8 ++ file)
      return cache
  if cache.isEmpty then return .error "no libraries resolved against the run path"
  let desc ← cache.foldlM (fun bytes lib paths => do
    if let some log := trace then log ("resolved ".toUTF8 ++ ⟨lib⟩ ++ " to ".toUTF8 ++ paths)
    return ((bytes ++ ⟨lib⟩).push 0 ++ paths).push 0)
    ByteArray.empty
  return .ok (desc.push 0)

def descriptor (names : List (Nat × ByteArray)) (trace : Option (ByteArray → IO Unit) := none) : IO (Except String ByteArray) :=
  resolve searchHint readableFile names trace

end Editor.ResolutionSearch
