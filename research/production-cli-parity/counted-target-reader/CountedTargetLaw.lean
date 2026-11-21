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


attribute [local irreducible] pathNameSource retainChanged PathVersionNeeds.check hasRequestRole normalize policies setMeaning someMeaning
private theorem elected_ok (h : checkElected src source target text force out present = .ok z) : z = out := by
  unfold checkElected at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat first | split at h | contradiction | exact (Except.ok.inj h).symm
attribute [local irreducible] checkElected need
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
theorem all_checks (src out text : ByteArray) (source : PathNameSource) (force present : Bool) :
    check src source text force out present = oldCheck src source text force out present := by
  unfold check oldCheck checkedTarget
  cases req : need (hasRequestRole source text) "no acquired DYNAMIC for requested path" <;>
    simp only [req,bind,Except.bind,Except.map]
  case ok =>
    cases ht : pathNameSource out with
    | error => rfl
    | ok opt =>
      cases opt with
      | none => rfl
      | some t =>
        dsimp only
        cases h : checkElected src source t text force out present with
        | error => rfl
        | ok val => simp [elected_ok h,pure,Except.pure]
theorem all_counted (src out raw : ByteArray) (source : PathNameSource) (force : Bool) :
    checkRaw src source raw force out = oldRaw src source raw force out := by
  unfold oldRaw checkRaw oldCheck checkedTarget
  dsimp only
  generalize raw.extract 0 (raw.data.findIdx (· == 0)) = text
  cases req : need (hasRequestRole source text) "no acquired DYNAMIC for requested path" <;>
    simp only [req,bind,Except.bind,Except.map]
  case ok =>
    cases ht : pathNameSource out with
    | error => rfl
    | ok opt =>
      cases opt with
      | none => rfl
      | some t =>
        dsimp only
        cases h : checkElected src source t text force out true with
        | error => rfl
        | ok val => have eq := elected_ok h; subst val; simp only [pure,Except.pure,ht]
end Patchelf.Elf.ClassView.MappedPathSet
#print axioms Patchelf.Elf.ClassView.MappedPathSet.all_checks
#print axioms Patchelf.Elf.ClassView.MappedPathSet.all_counted
