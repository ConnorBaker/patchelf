import Patchelf.Elf.ResolutionCache
import Patchelf.Elf.StoredRunpathStop
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO UInt32 := do
  let [input] := args | throw (IO.userError "input")
  let src ← IO.FS.readBinFile input
  match StoredRunpath.read src with
  | .error e => IO.println s!"numeric reader refuses: {e}"
  | .ok (r,_) => IO.println s!"raw absent: {r.rows.all DynamicRows.retained}"
  let v ← IO.ofExcept (view src)
  IO.println s!"named cache: {(v.section src ResolutionCache.sectionName).isOk}"
  match v.runtimeCacheNotes src with
  | .error e => IO.println s!"runtime notes refuse: {e}"
  | .ok notes => IO.println s!"runtime caches: {notes.length}"
  match parse src with
  | .error _ => IO.println "typed source parse refuses"
  | .ok parsed =>
    match ResolutionCache.prepareEdit src parsed.elf with
    | .error e => IO.println s!"prior cache edit refuses: {e}"
    | .ok (out,_,_) => IO.println s!"prior cache edit identity: {out == src}"
  return 0
