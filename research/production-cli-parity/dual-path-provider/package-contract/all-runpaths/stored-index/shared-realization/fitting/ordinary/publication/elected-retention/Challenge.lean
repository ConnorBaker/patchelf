import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet
namespace Chall
def electedRetain (a b : ByteArray) (s t : PathNameSource) : Except String Unit :=
  if b == a then pure () else do
    retainRuntimeRelocations a b
    retainObjectValues a b (← initialObjectsAt a s) (← initialObjectsAt b t)

theorem same {s t : PathNameSource} (hs : pathNameSource a = .ok (some s))
    (ht : pathNameSource b = .ok (some t)) : electedRetain a b s t = retainChanged a b := by
  simp only [electedRetain, retainChanged, initialObjects, hs, ht, bind, Except.bind]

def run (a b : ByteArray) : Except String (List (Except String Unit)) := do
  let some s ← pathNameSource a | throw "missing input"
  let some t ← pathNameSource b | throw "missing output"
  let fake := {s with view := {s.view with sections := s.view.sections.map fun sec =>
    if sec.kind == 2 then {sec with file := {sec.file with len := sec.file.len+1}} else sec}}
  let raw := "$ORIGIN/../lib".toUTF8
  let cmp := fun z => (checkElected a z t raw true b).map (fun _ => ())
  return [cmp s, electedRetain a b s t, cmp fake, electedRetain a b fake t,retainChanged a b]
end Chall
#print axioms Chall.same
def main : List String → IO Unit
  | [src,dst] => do IO.println (repr (Chall.run (← IO.FS.readBinFile src) (← IO.FS.readBinFile dst)))
  | _ => throw (IO.userError "src dst")
