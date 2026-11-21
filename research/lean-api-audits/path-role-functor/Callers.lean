import Compare
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.NeededReplacement Patchelf.Elf.StoredNeeded
namespace Compare
def strictCaller (before after : List StringRefs)
    (requested : Option (Nat × ByteArray)) (names : List (ByteArray × ByteArray)) : Except String Unit :=
  need (before.length == after.length && before.isEqv after fun old new =>
    observePathRole new == request (F:=Id) requested names (observePathRole old))
    "published dynamic strings differ from their role requests"

def partialCaller (input proposed text : ByteArray) (pairs : List Names) (force joint : Bool) :
    Except String ByteArray := do
  let .ok v := view input | return proposed
  unless v.linuxI386 input do return proposed
  let .ok before := providerRows input v | return proposed
  let wanted := before.map fun rows => request (F:=Option) (some (if force then 15 else 29,text)) pairs (observePathRole rows)
  let check := fun out => do
    let after ← providerRows out (← view out)
    need (after.map observePathRole == wanted) "published dynamic strings differ from their role requests"
  match check proposed with
  | .ok () => return proposed
  | .error why =>
    unless joint do throw why
    (providerPathSpelling input (some text) pairs check true).mapError fun _ => why

/-- The original file elects which ordered provider names each candidate must realize. -/
def bareCaller? (src : ByteArray) (pairs : List Names) : Option (ByteArray → Except String Unit) := do
  guard (src[4]? == some 1 && src[5]? == some 1)
  let v ← (view src).toOption
  guard (v.i386Pages src).isSome
  let before ← (providerRows src v).toOption
  let wanted := before.map (renameRefs (F:=Option) pairs)
  return fun out => do
    let after ← if out == src then pure before else providerRows out (← view out)
    need (after == wanted) "replacement changes retained dynamic strings"


theorem strictCaller_eq (before after req names) : strictCaller before after req names = checkPathRoleRequest before after req names := by
  simp only [strictCaller,checkPathRoleRequest,strict]
  rfl
theorem partialCaller_eq (src raw text pairs force joint) : partialCaller src raw text pairs force joint = originalProviderSet src raw text pairs force joint := by
  simp only [partialCaller,originalProviderSet,partialSet]
  rfl
theorem bareCaller_eq (src pairs) : bareCaller? src pairs = providerCheck? src pairs := rfl
end Compare
#print axioms Compare.strictCaller_eq
#print axioms Compare.partialCaller_eq
#print axioms Compare.bareCaller_eq
