import Patchelf.Elf.ClassCacheInvalidation
open Patchelf Elf ClassView

def main : IO Unit := do
 let b ← IO.FS.readBinFile "version-alias.so"
 let before := cacheRemovalRoles b
 IO.println s!"originalRoles={before.isOk}"
 if let .error e := before then IO.println e
 let p ← IO.ofExcept (cacheErasure b)
 let out := p.val.output b
 let after := cacheRemovalRoles out
 IO.println s!"afterRoles={after.isOk}"
 if let .error e := after then IO.println e
