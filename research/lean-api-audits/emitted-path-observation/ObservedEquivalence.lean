import Patchelf.CLI.PathOccurrences
namespace Patchelf.Elf.ClassView.MappedPathSet
def oldCheck (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  let some target ← pathNameSource out | throw "missing emitted path/name roles"
  need (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force
    else setMeaning source.meaning text force))
    "requested path or retained symbol/string meaning changed"
  need (policies target == policies source) "retained dynamic policy changed"
  retainChanged src out
  return out

def oldCheckRaw (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let out ← oldCheck src source visible force out true
  let some target ← pathNameSource out | throw "missing counted target"
  need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
  need (retainsCounted target raw)
    "section path does not retain full counted operand"
  return out


attribute [local irreducible] pathNameSource normalize someMeaning setMeaning policies hasRequestRole retainChanged

theorem check_eq_old (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool) :
    check src source text force out presentEmpty = oldCheck src source text force out presentEmpty := by
  unfold check checkObserved oldCheck
  change (Functor.map (f := Except String) (fun _ : {target : PathNameSource // pathNameSource out = .ok (some target)} => out) _) = _
  simp only [map_bind]
  congr 1
  funext _
  cases h : pathNameSource out with
  | error e => rfl
  | ok target =>
    cases target with
    | none => rfl
    | some target => simp only [map_bind, map_pure]; rfl


theorem checkRaw_eq_old (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : checkRaw src source raw force out = oldCheckRaw src source raw force out := by
  simp only [oldCheckRaw, ← check_eq_old, checkRaw, check]
  cases h : checkObserved src source (raw.extract 0 (raw.data.findIdx (· == 0))) force out true with
  | error e => simp only [Except.map, Bind.bind, Except.bind]
  | ok target => simp only [Except.map, Bind.bind, Except.bind, target.property]


def oldFinish (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (candidate : ByteArray) : Except String ByteArray := do
  let out := (cleanup src source candidate).toOption.getD candidate
  oldCheck src source text force out


def oldChooseSet (src : ByteArray) (source : Option PathNameSource) (text : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray) : Except String ByteArray := do
  let some source := source | ordinary
  if let .ok same := oldCheck src source text force src then return same
  match ordinary >>= oldFinish src source text force with
  | .ok out => return out
  | .error _ =>
    match stored src source (if force then 15 else 29) text >>= oldFinish src source text force with
    | .ok out => return out
    | .error _ => shortened src source text force >>= oldFinish src source text force


def oldChooseRawSet (src : ByteArray) (source : Option PathNameSource) (raw : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray) : Except String ByteArray :=
  if raw.data.contains 0 then do
    match source with
    | none => ordinary
    | some source => do
      need (hasRequestRole source raw) "no acquired DYNAMIC for counted path"
      if let .ok same := oldCheckRaw src source raw force src then return same
      match ordinary >>= oldCheckRaw src source raw force with
      | .ok out => return out
      | .error _ =>
        match rawSpelling src source raw force >>= oldCheckRaw src source raw force with
        | .ok out => return out
        | .error _ => moveRawPool src source raw force >>= oldCheckRaw src source raw force
  else oldChooseSet src source raw force ordinary

theorem finish_eq_old (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool) (candidate : ByteArray) :
    finish src source text force candidate = oldFinish src source text force candidate := by
  simp only [finish, oldFinish, check_eq_old]

theorem check_fun_eq : @check = @oldCheck := by
  funext src source text force out presentEmpty
  exact check_eq_old src source text force out presentEmpty

theorem finish_fun_eq : finish = oldFinish := by
  funext src source text force candidate
  exact finish_eq_old src source text force candidate

theorem checkRaw_fun_eq : checkRaw = oldCheckRaw := by
  funext src source raw force out
  exact checkRaw_eq_old src source raw force out

theorem chooseSet_eq_old (src : ByteArray) (source : Option PathNameSource) (text : ByteArray) (force : Bool) (ordinary : Except String ByteArray) :
    chooseSet src source text force ordinary = oldChooseSet src source text force ordinary := by
  simp only [chooseSet, oldChooseSet, check_eq_old, finish_fun_eq]
  rfl

theorem chooseRawSet_eq_old (src : ByteArray) (source : Option PathNameSource) (raw : ByteArray) (force : Bool) (ordinary : Except String ByteArray) :
    chooseRawSet src source raw force ordinary = oldChooseRawSet src source raw force ordinary := by
  simp only [chooseRawSet, oldChooseRawSet, checkRaw_fun_eq, chooseSet_eq_old]
  rfl
end Patchelf.Elf.ClassView.MappedPathSet

namespace Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView
def oldCheck (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  if !multiple s then
    if raw.data.contains 0 then return ← MappedPathSet.oldCheckRaw src s raw force out
    return ← MappedPathSet.oldCheck src s raw force out
  let some target ← pathNameSource out | throw "missing emitted path roles"
  checkCounted src s target raw force
  need (MappedPathSet.normalize target.meaning == (← goal src s raw force)) "published search-path occurrences differ"
  need (MappedPathSet.policies target == MappedPathSet.policies s) "retained dynamic policy changed"
  MappedPathSet.retainChanged src out
  return out

def oldChoose (src : ByteArray) (source : Option PathNameSource) (raw : ByteArray) (force : Bool)
    (ordinary : Except String ByteArray) : Except String ByteArray := do
  if let some s := source then
    if multiple s then return ← ordinary >>= oldCheck src s raw force
  MappedPathSet.oldChooseRawSet src source raw force ordinary
theorem check_eq_old (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool) (out : ByteArray) :
    check src s raw force out = oldCheck src s raw force out := by
  simp only [check, oldCheck, MappedPathSet.check_fun_eq, MappedPathSet.checkRaw_fun_eq]
  rfl

theorem check_fun_eq : check = oldCheck := by
  funext src s raw force out
  exact check_eq_old src s raw force out

theorem choose_eq_old (src : ByteArray) (s : Option PathNameSource) (raw : ByteArray) (force : Bool) (ordinary : Except String ByteArray) :
    choose src s raw force ordinary = oldChoose src s raw force ordinary := by
  simp only [choose, oldChoose, check_fun_eq, MappedPathSet.chooseRawSet_eq_old]
  rfl
end Patchelf.CLI.PathOccurrences
