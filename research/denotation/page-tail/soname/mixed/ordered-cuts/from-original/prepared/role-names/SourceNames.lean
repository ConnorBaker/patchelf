import Patchelf.Elf.PathRoleRequest
import RoleElection
import PublicationProjection
import Image
open Patchelf Elf ClassView MappedPathSet I386Image PoolSource
namespace OrdinaryNames
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def atIndex (pool name : ByteArray) (index : Nat) : E (PLift ((StringTable.mk pool).lookup index = some name)) := do
  let ⟨plain⟩ ← demand (name.data.contains 0=false) "name contains NUL"
  let ⟨h⟩ ← demand (pool.extract index (index+name.size+1)=name.push 0) "elected name bytes through NUL"
  return ⟨(StringTable.lookup_of_stored_bytes _ _ _ h).trans
    (congrArg some (PackageRpath.Publication.visible_of_plain name plain))⟩

private def step (p : ByteArray) (row : Nat × Nat) (acc : PathStrings) : E (ForInStep PathStrings) := do
  let (t,i) := row
  if pathStringTag t then
    let text := (StringTable.mk p).lookup i
    need (text.isSome || t == 15 || t == 29) "invalid retained dynamic string"
    return .yield (acc.push (t,text))
  return .yield acc

private def scan (p : ByteArray) (keep paths : List (Nat × Option ByteArray)) (acc : PathStrings) :
    (rs : List (Nat × Nat)) → E {xs // forIn rs acc (step p)=.ok xs ∧
      (observePathRole xs).retained.toList=(observePathRole acc).retained.toList++keep ∧
      (observePathRole xs).paths.toList=(observePathRole acc).paths.toList++paths}
  | [] => do
    let ⟨k⟩ ← demand (keep=[]) "missing retained row"
    let ⟨q⟩ ← demand (paths=[]) "missing requested row"
    return ⟨acc,rfl,by simp [k],by simp [q]⟩
  | (tag,i)::tail => do
    if enrolled : pathStringTag tag then
      if path : pathTag tag then
        match paths with
        | (k,some n)::ns =>
          let ⟨eq⟩ ← demand (tag=k) "wrong path tag"
          let ⟨atName⟩ ← atIndex p n i
          let ⟨xs,h,kept,ps⟩ ← scan p keep ns (acc.push (tag,some n)) tail
          return ⟨xs,by simpa [List.forIn_cons,step,enrolled,atName,need,bind,Except.bind,pure,Except.pure] using h,
            by simpa [Array.filter_push, path] using kept,
            by simpa [Array.filter_push,path,←eq] using ps⟩
        | _ => throw "unexpected path row"
      else
        match keep with
        | (k,some n)::ns =>
          let ⟨eq⟩ ← demand (tag=k) "wrong retained row order"
          let ⟨atName⟩ ← atIndex p n i
          let ⟨xs,h,kept,ps⟩ ← scan p ns paths (acc.push (tag,some n)) tail
          return ⟨xs,by simpa [List.forIn_cons,step,enrolled,atName,need,bind,Except.bind,pure,Except.pure] using h,
            by simpa [Array.filter_push,path,←eq] using kept,
            by simpa [Array.filter_push,path] using ps⟩
        | _ => throw "unexpected retained row"
    else
      let ⟨xs,h,k,q⟩ ← scan p keep paths acc tail
      return ⟨xs,by simpa [List.forIn_cons,step,enrolled,pure,Except.pure,bind,Except.bind] using h,k,q⟩

def role (t : PathNameRole) (target : PathRoleValue (Option ByteArray)) (decode : Decoded t) :
    E (PLift (observePathRole t.strings=target)) := do
  let ⟨xs,h,k,q⟩ ← scan t.pool target.retained.toList target.paths.toList #[] t.rows.toList
  have got : pathRoleStrings t.pool t.rows=.ok xs := by
    simpa only [pathRoleStrings,bind_pure,←Array.forIn_toList] using h
  have eq := Except.ok.inj (decode.symm.trans got)
  have keepEq : (observePathRole xs).retained=target.retained := Array.toList_inj.mp (by simpa using k)
  have pathEq : (observePathRole xs).paths=target.paths := Array.toList_inj.mp (by simpa using q)
  return ⟨by rw [eq]; exact congr (congrArg PathRoleValue.mk keepEq) pathEq⟩
end OrdinaryNames
