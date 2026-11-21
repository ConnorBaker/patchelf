import Names
open Patchelf.Elf Patchelf.Elf.ClassView CacheRemoval
-- Suppressing a selected malformed offset suppresses its real reader error.
example : ([(1,0)].filter (fun _ => false)).mapM (readRef ByteArray.empty)
    ≠ (List.filter (fun _ => false) <$> ([(1,0)].mapM (readRef ByteArray.empty))) := by
  change Except.ok [] ≠ Except.error "invalid dynamic string"
  intro equal; cases equal
-- The concrete linked REMOVE mask keeps unreadable original NEEDED rows.
example : keepKey ByteArray.empty [ByteArray.empty] (1,0) = true := by decide +kernel
#print axioms CacheRemoval.refs_removed
#print axioms CacheRemoval.selectOk
