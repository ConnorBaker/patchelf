import EnrolledName
import Applied
open Patchelf Elf ClassView StoredNeeded CLI
namespace SourceWindow.LinkedName

def consumers (va : Nat) (mask : UInt8) (key : ByteArray) (t r : Nat) (name : ByteArray) : List FileConsumer :=
  ⟨"enrolled linked symbol",fun src out => need (read t r src == some name && read t r out == some name) "absent or changed enrolled linked symbol"⟩ ::
    observers va mask key

def certified (src text key name : ByteArray) (va : Nat) (mask : UInt8) (t r : Nat)
    (witness : Option UInt8 := none) :
    Except String {out // proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := consumers va mask key t r name} src out = .ok () ∧
      read t r out = some name ∧
      ∀ d f (opts : Options), opts.forceRpath = false → ∀ pair,
        pathOrNeededBytes (args text d f) opts src out = .ok pair → pair = (out,some out)} := do
  let o ← elect src t r
  if original : o.name = name then
    if FileByte.contains o.name.data key.data then throw "enrolled linked symbol contains the complete registered hash"
    let ⟨(out,ws),emitted,offer,accepted,delivered⟩ ← deliveryPlan src text key va mask witness
    if licensed : Licensed src ws o.uses then
      have eq : emit src ws = out := emitted
      have fresh : read t r out = some name := by
        rw [←eq,←original]
        exact read_emit o.identified o.parsed o.elected o.fit o.nz o.found licensed
      return ⟨out,offer,by
        change ((need (read t r src == some name && read t r out == some name) _ : Except String Unit) >>= fun _ =>
          checkFileContext {consumers := observers va mask key} src out) = .ok ()
        simp [same_source o,original,fresh,need,accepted,bind,Except.bind,pure,Except.pure],fresh,delivered⟩
    throw "writes conflict with the enrolled linked symbol's selectors or first-NUL spelling"
  throw "original linked symbol differs from package registration"

end SourceWindow.LinkedName
#print axioms SourceWindow.LinkedName.certified
