import Apps
import Proof

namespace Patchelf.Research.Apps
open Elf Elf.ClassView MappedPathSet
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def elected (src : ByteArray) (qs : Request) : Except String Origins :=
  if qs.isEmpty then .ok [] else origins src qs

def readWatch (src : ByteArray) (qs : Request) : Except String Reading :=
  sampled src <$> elected src qs

structure Result (qs : Request) (before : Reading) (source : PathNameSource)
    (text : ByteArray) (force : Bool) where
  bytes : ByteArray
  application : readWatch bytes qs = .ok before
  path : (Option.map normalize <$> pathNameRoles bytes) = .ok (some (setMeaning source.meaning text force))

def accept (src : ByteArray) (qs : Request) (before : Reading) (source : PathNameSource)
    (text : ByteArray) (force : Bool) (candidate : ByteArray) :
    Except String (Result qs before source text force) :=
  match e : check src source text force candidate with
  | .error msg => .error msg
  | .ok out =>
    match r : readWatch out qs with
    | .error msg => .error msg
    | .ok now =>
      if eq : now == before then .ok ⟨out,(eq_of_beq eq) ▸ r,(checked_meaning e).1 ▸ (checked_meaning e).2⟩
      else .error "requested mapped application bytes changed"

def choose (src : ByteArray) (qs : Request) (before : Reading) (source : PathNameSource)
    (text : ByteArray) (force : Bool) (ordinary : Unit → Except String ByteArray) := do
  let accept' := accept src qs before source text force
  let finish' := fun candidate => do
    let o ← elected candidate qs
    let spans := o.flatMap Prod.snd
    let out := (cleanup src source candidate spans).toOption.getD candidate
    accept' out
  accept' src <|> (ordinary () >>= finish')
    <|> (stored src source (if force then 15 else 29) text >>= finish')
    <|> (shortened src source text force >>= finish')

def set (src : ByteArray) (qs : Request) (text : ByteArray) (force : Bool) (ordinary : Unit → Except String ByteArray) :
    Except String ByteArray := do
  need (!text.data.contains 0) "counted text with embedded NUL requires a separate storage contract"
  let some source ← pathNameSource src | throw "expected AArch64 ET_DYN path source"
  let before ← readWatch src qs
  let out ← choose src qs before source text force ordinary
  return out.bytes
end Patchelf.Research.Apps
