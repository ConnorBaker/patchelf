import JointElection
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

structure Owner (src : ByteArray) where
  source : MappedRequirements.Source
  main : Nat
  opened : Nat
  header : view src = .ok source.view
  pages : source.view.i386Pages src = some source.layers
  origins : source.view.i386ProgramRoles src source.layers = .ok [main,opened]
  elected : MappedRequirements.elect src = .ok (some source)

def owner (src : ByteArray) : Except String (Owner src) := do
  let ⟨v,h⟩ ← record (view src)
  match layers : v.i386Pages src with
  | none => throw "expected i386 LOAD roles"
  | some ls =>
    let ⟨os,oe⟩ ← record (v.i386ProgramRoles src ls)
    match os with
    | [p,q] =>
      let ⟨names,nr⟩ ← record (v.dynamicStrings src)
      let ⟨objects,ors⟩ ← record (objectLocations v src)
      let ⟨data,dr⟩ ← record (objectValues v src ls objects)
      let ⟨a,ar⟩ ← record (MappedRequirements.readRole v src ls p)
      let ⟨b,br⟩ ← record (MappedRequirements.readRole v src ls q)
      return ⟨⟨v,ls,names,[a,b],objects,data⟩,p,q,h,layers,oe,elect_of_two h layers oe nr ors dr ar br⟩
    | _ => throw "expected main and opened program roles"

end VersionWord.Joint
