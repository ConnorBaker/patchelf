import Patchelf.CLI.Flags
namespace Patchelf.CLI
open Elf

theorem cache_removal_default (src out : ByteArray) (alt : Unit → Except String ByteArray) :
    cacheRemovalPublication src out alt = cachePublication src out alt := by
  simp only [cacheRemovalPublication,Bool.false_and,Bool.false_eq_true,↓reduceIte]

theorem cache_removal_identity (src : ByteArray) (alt : Unit → Except String ByteArray) (invalidate : Bool) :
    cacheRemovalPublication src src alt invalidate = .ok src := by
  have same : (src == src) = true := by cases src; exact beq_self_eq_true _
  have different : (src != src) = false := by change (!(src == src)) = false; rw [same]; rfl
  simp only [cacheRemovalPublication,cachePublication,different,Bool.and_false,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  rfl

theorem cache_removal_cachefree (src out : ByteArray) (alt : Unit → Except String ByteArray)
    (source : ((StoredNeeded.noRuntimeCache src.size).run src).isOk = true) :
    cacheRemovalPublication src out alt true = cachePublication src out alt := by
  simp only [cacheRemovalPublication,source,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]

#print axioms cache_removal_default
#print axioms cache_removal_identity
#print axioms cache_removal_cachefree
end Patchelf.CLI
