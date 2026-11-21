import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI ClassView StoredNeeded
namespace CacheTerminal
theorem framed (src : ByteArray) (ws : Words) (reads : List Span)
    (old : (noRuntimeCache src.size).run src = .ok ((),reads))
    (rights : Licensed src ws reads) (alternative) :
    cacheRemovalPublication src (emit src ws) alternative false = .ok (emit src ws) := by
  have fresh := (noRuntimeCache src.size).replay old (fun _ h => emit_read rights h)
  simp only [cacheRemovalPublication,Bool.false_and,Bool.false_eq_true,if_false,cachePublication]
  split <;> simp [old,emit_size,fresh,bind,Except.bind,pure,Except.pure]
#print axioms framed
end CacheTerminal
