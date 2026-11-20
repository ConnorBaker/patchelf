import ErasedVersionSections
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let v ← IO.ofExcept (view src)
    let some (n,rt) ← IO.ofExcept (cacheOwner src pe.elf) | throw (IO.userError "missing cache owner")
    let p := v.shBase 2
    let (allowed,row) ← IO.ofExcept (compactRow pe.elf src (src.extract p (p+64)) n p)
    let ds := fun (bs : ByteArray) (w : View) => (PathVersionNeeds.sections bs w).map (List.map List.length)
    let g ← IO.ofExcept (geometry src pe.elf n rt)
    let x ← IO.ofExcept (assignments src pe.elf n g)
    let dst := emit src x.val
    let t ← IO.ofExcept (view dst)
    let (actual,_) ← IO.ofExcept (removeWithProgramMap src pe.elf)
    IO.println s!"{file.splitOn "/" |>.getLast!}: owner={n} compactRow={allowed} count={Reader.readU32 row 44} license={decide (Licensed src x.val [])} emitted=actual:{actual==dst} counts={CacheRoles.countAt v src 2}/{CacheRoles.countAt t dst 2} demands={repr (ds src v)}/{repr (ds dst t)}"
