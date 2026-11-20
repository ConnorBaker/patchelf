import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace CheckerSharing.Reference
open MappedPathSet
def checkElected (src : ByteArray) (source target : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  need (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force
    else setMeaning source.meaning text force))
    "requested path or retained symbol/string meaning changed"
  need (policies target == policies source) "retained dynamic policy changed"
  retainChanged src out
  PathVersionNeeds.check src source out target
  return out

def check (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  let some target ← pathNameSource out | throw "missing emitted path/name roles"
  checkElected src source target text force out presentEmpty

def checkRaw (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let out ← check src source visible force out true
  let some target ← pathNameSource out | throw "missing counted target"
  need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
  need (retainsCounted target raw)
    "section path does not retain full counted operand"
  return out

end CheckerSharing.Reference
namespace CheckerSharing
open MappedPathSet
attribute [local irreducible] Patchelf.Elf.ClassView.pathNameSource
theorem retained_eq (src out : ByteArray) (target : PathNameSource)
    (h : pathNameSource out = .ok (some target)) :
    retainChangedUsing src out (fun _ => initialObjectsAt out target) = retainChanged src out := by
  have after : initialObjects out = initialObjectsAt out target := by
    unfold initialObjects
    rw [h]
    rfl
  unfold retainChanged retainChangedUsing
  rw [after]

 theorem read_eq (src : ByteArray) (source target : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (h : pathNameSource out = .ok (some target)) (empty : Bool) :
    checkRead src source target text force out empty = checkElected src source target text force out empty := by
  unfold checkRead checkElected
  rw [show (fun _ : Unit => retainChangedUsing src out (fun _ => initialObjectsAt out target)) =
    (fun _ : Unit => retainChanged src out) from funext (fun _ => retained_eq src out target h)]

 theorem elected_eq (src : ByteArray) (source target : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (empty : Bool) :
    checkElected src source target text force out empty = Reference.checkElected src source target text force out empty := rfl

attribute [local irreducible] Patchelf.Elf.ClassView.MappedPathSet.checkRead
  Patchelf.Elf.ClassView.MappedPathSet.checkElected CheckerSharing.Reference.checkElected

 theorem check_eq (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (empty : Bool) :
    check src source text force out empty = Reference.check src source text force out empty := by
  unfold check Reference.check
  cases h : pathNameSource out with
  | error e => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some target =>
      apply congrArg (fun k : Unit → Except String ByteArray =>
        (need (hasRequestRole source text) "no acquired DYNAMIC for requested path") >>= k)
      funext done
      exact (read_eq src source target text force out h empty).trans (elected_eq src source target text force out empty)
private theorem elected_returns (h : Reference.checkElected src source target text force out empty = .ok result) : result = out := by
  simp only [Reference.checkElected,need,Bind.bind,Except.bind,pure,Except.pure] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  cases hr : retainChanged src out <;> simp only [hr] at h
  · cases h
  · cases hv : PathVersionNeeds.check src source out target <;> simp only [hv,Except.ok.injEq] at h
    · cases h
    · exact h.symm

theorem raw_eq (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : checkRaw src source raw force out = Reference.checkRaw src source raw force out := by
  unfold checkRaw Reference.checkRaw Reference.check
  cases hn : need (hasRequestRole source (raw.extract 0 (raw.data.findIdx (· == 0)))) "no acquired DYNAMIC for requested path" with
  | error e => simp only [hn,Bind.bind,Except.bind]
  | ok done =>
    cases hr : pathNameSource out with
    | error e => simp only [hn,Bind.bind,Except.bind]
    | ok optional =>
      cases optional with
      | none => simp only [hn,Bind.bind,Except.bind]; rfl
      | some target =>
        simp only [hn,Bind.bind,Except.bind]
        rw [read_eq src source target _ force out hr true,elected_eq]
        cases he : Reference.checkElected src source target _ force out true with
        | error e => rfl
        | ok result =>
          obtain rfl := elected_returns he
          simp only [hr]
end CheckerSharing
