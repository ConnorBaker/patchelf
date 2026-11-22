import AcquireWindow
import TailResources
import Delivery
open Patchelf Elf ClassView CLI StoredNeeded
namespace SourceWindow
private def assume' (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def deliveredOriginal (src text key : ByteArray) (va : Nat) (mask : UInt8) (witness : Option UInt8 := none) :
    Except String {out // proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := observers va mask key} src out = .ok () ∧
      ∀ d f (opts : Options), opts.forceRpath = false →
        ∀ pair, pathOrNeededBytes (args text d f) opts src out = .ok pair → pair = (out,some out)} := do
  let ⟨(out,ws),image,offer,accepted⟩ ← planned src text key va mask witness
  let ⟨_,dt,held⟩ ← tails src ws
  let ⟨wide⟩ ← assume' (src[4]? = some 2) "different class"
  let ⟨little⟩ ← assume' (src[5]? = some 1) "different byte order"
  let ⟨cpu⟩ ← assume' (src[18]? = some 183) "different machine"
  let ⟨e,registered⟩ ← marked (PathOccurrences.evidence src text false)
  let .registered (some _) := e | throw "no original registered path"
  let ⟨diff⟩ ← assume' (src ≠ out) "unchanged proposal"
  have representation : emit src ws = out := image
  return ⟨out,offer,accepted,fun d f opts mode _ yes =>
    delivered text src out d f opts (mode ▸ registered) diff wide little cpu dt (representation ▸ held) yes⟩
end SourceWindow
#print axioms SourceWindow.deliveredOriginal
