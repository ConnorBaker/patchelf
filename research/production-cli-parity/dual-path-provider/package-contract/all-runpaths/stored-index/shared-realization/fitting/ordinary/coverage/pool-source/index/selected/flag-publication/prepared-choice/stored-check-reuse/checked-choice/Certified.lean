module
public import Patchelf.Elf.MappedPathSet
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet
namespace Certified

def accepted (src : ByteArray) (s t : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String Unit := do
  need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
  need (normalize t.meaning == (if presentEmpty then someMeaning s.meaning text force
    else setMeaning s.meaning text force)) "requested path or retained symbol/string meaning changed"
  need (policies t == policies s) "retained dynamic policy changed"
  retainChanged src out
  PathVersionNeeds.check src s out t

def elected (src : ByteArray) (s t : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  accepted src s t text force out presentEmpty
  return out

abbrev Checked (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (presentEmpty : Bool := false) := {out : ByteArray // ∃ t, pathNameSource out = .ok (some t) ∧
      accepted src s t text force out presentEmpty = .ok ()}

def inspect (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String (Checked src s text force presentEmpty) := do
  need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
  match read : pathNameSource out with
  | .error e => .error e
  | .ok none => throw "missing emitted path/name roles"
  | .ok (some t) => match h : accepted src s t text force out presentEmpty with
    | .error e => .error e
    | .ok () => .ok ⟨out,t,read,h⟩

def checked (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray :=
  (inspect src s text force out presentEmpty).map Subtype.val

def finishKnown (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (candidate : ByteArray) (recover : Option (ByteArray → Except String ByteArray) := none) :
    Except String (Checked src s text force) := do
  let out := (cleanup src s candidate).toOption.getD candidate
  let test := inspect src s text force
  match test out with
  | .ok value => return value
  | .error first =>
    if let some alternate := recover then
      if let .ok value := alternate out >>= test then return value
    throw first

def finishBytes (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (candidate : ByteArray) (recover : Option (ByteArray → Except String ByteArray) := none) :=
  (finishKnown src s text force candidate recover).map Subtype.val

def remaining (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (ordinary : Except String ByteArray) (recover : Option (ByteArray → Except String ByteArray) := none) :=
  let complete := fun out => finishKnown src s text force out recover
  (ordinary >>= complete).orElseLazy fun _ =>
    (stored src s (if force then 15 else 29) text >>= complete).orElseLazy fun _ =>
      shortened src s text force >>= complete

def chooser (src : ByteArray) (source : Option PathNameSource) (text : ByteArray) (force : Bool)
    (ordinary : Except String ByteArray) (recover : Option (ByteArray → Except String ByteArray) := none) := do
  let some s := source | ordinary
  ((inspect src s text force src).orElseLazy fun _ => remaining src s text force ordinary recover).map Subtype.val

end Certified
