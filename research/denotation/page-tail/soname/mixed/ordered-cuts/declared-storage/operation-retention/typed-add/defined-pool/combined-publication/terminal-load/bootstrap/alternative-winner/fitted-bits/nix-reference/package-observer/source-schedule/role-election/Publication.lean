import Accepted
import AcquireWindow
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow
namespace StoredDispatch

def qualified (src text key : ByteArray) (va : Nat) (mask : UInt8) (witness : Option UInt8 := none) :
    E {out // proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := observers va mask key} src out = .ok () ∧
      ∀ d f (opts : Options), opts.forceRpath = false →
        pathOrNeededBytes (args text d f) opts src out = .ok (out,some out)} := do
  let ⟨(out,ws),image,offer,context⟩ ← planned src text key va mask witness
  let a ← prepare src text ws
  return ⟨out,offer,context,by change emit src ws = out at image; rw [←image]; exact a.publish⟩

/-- Once the actual chooser calls its alternative publication arm, this is the complete
    remaining action, including the write, chmod and warning of commitChecked. -/
theorem reached (src text key out : ByteArray) (va : Nat) (mask : UInt8) (dest file : String)
    (opts : Options) (mode : opts.forceRpath=false) (readers : opts.consumers=observers va mask key)
    (context : checkFileContext {consumers:=observers va mask key} src out=.ok ())
    (prepared : ∀ d f (o : Options), o.forceRpath=false →
      pathOrNeededBytes (args text d f) o src out=.ok (out,some out)) :
    ∃ ok, publishPathOrNeeded (args text dest file) opts file src out =
      commitChecked (args text dest file) opts file src (out,some out) ok := by
  have accepted : checkFileContext opts src out=.ok () := by
    simpa only [checkFileContext,readers] using context
  refine ⟨accepted,?_⟩
  unfold publishPathOrNeeded
  rw [prepared _ _ _ mode]
  change (pure (f := IO) (out,some out) >>= _) = _
  change commitPrepared _ _ _ _ (out,some out) = _
  unfold commitPrepared
  split <;> simp_all
end StoredDispatch
#print axioms StoredDispatch.qualified
#print axioms StoredDispatch.reached
