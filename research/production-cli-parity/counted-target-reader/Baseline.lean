import Patchelf.Elf.MappedPathSet
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded
def oldCheck (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  let some target ← pathNameSource out | throw "missing emitted path/name roles"
  checkElected src source target text force out presentEmpty

def oldRaw (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let out ← oldCheck src source visible force out true
  let some target ← pathNameSource out | throw "missing counted target"
  need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
  need (retainsCounted target raw)
    "section path does not retain full counted operand"
  return out


theorem baseline : @oldCheck = @check ∧ @oldRaw = @checkRaw := ⟨rfl,rfl⟩
end Patchelf.Elf.ClassView.MappedPathSet
#print axioms Patchelf.Elf.ClassView.MappedPathSet.baseline
