import Elected
import OriginalPreparation
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow
namespace StoredDispatch

structure Accepted (src raw : ByteArray) (ws : Words) extends Pair src ws raw where
  publish : ∀ d f (opts : Options), opts.forceRpath = false →
    pathOrNeededBytes (args raw d f) opts src (emit src ws) = .ok (emit src ws,some (emit src ws))

def prepare (src raw : ByteArray) (ws : Words) : E (Accepted src raw ws) := do
  let p ← StoredPreflight.fromOriginal src raw ws
  let r ← resolve src ws raw
  have same := Option.some.inj (Except.ok.inj (p.acquired.symm.trans r.before))
  return ⟨r,p.apply r.fresh r.after (same ▸ r.effect) (same ▸ r.selectors)⟩
end StoredDispatch
#print axioms StoredDispatch.prepare
