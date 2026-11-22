import Attach
open Patchelf Patchelf.Elf ClassView MappedPathSet Certified
namespace InspectReview
attribute [local irreducible] pathNameSource accepted in
def direct (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (presentEmpty := false) : Except String (Checked src s text force presentEmpty) := do
  need (hasRequestRole s text) "no acquired DYNAMIC for requested path"
  let ⟨some t,read⟩ ← MonadAttach.attach (m := ExceptT String Id) (pathNameSource out) | throw "missing emitted path/name roles"
  let ⟨(),h⟩ ← MonadAttach.attach (m := ExceptT String Id) (accepted src s t text force out presentEmpty)
  return ⟨out,t,read,h⟩
attribute [local irreducible] pathNameSource accepted in
theorem direct_eq (src s text force out empty) : direct src s text force out empty =
    Certified.inspect src s text force out empty :=
  (core_eq_marked src s text force out empty).trans (matched src s text force out empty)
#print axioms direct_eq
end InspectReview
