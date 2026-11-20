import RuntimePair
import CrossRole
import WorldAcquisition
open Patchelf.Elf ClassView StoredNeeded
namespace CacheRoles

structure RoleLists (v u : View) (src : ByteArray) (ws : Words) (old fresh : List LoadPages)
    (is js : List Nat) (xs ys : List PathNameRole) where
  before : List PathNameRole
  after : List PathNameRole
  oldRead : forIn is xs (runtimeStep v src old) = .ok before
  newRead : forIn js ys (runtimeStep u (emit src ws) fresh) = .ok after
  same : before.map roleMeaning = after.map roleMeaning

def crossRoleList (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v u : View)
    (old fresh : List LoadPages) (is js : List Nat) (format : u.format = v.format) :
    Except String (RoleLists v u src ws old fresh is js [] []) :=
  go is js [] [] rfl
where
  go (is js : List Nat) (xs ys : List PathNameRole) (same : xs.map roleMeaning = ys.map roleMeaning) :
      Except String (RoleLists v u src ws old fresh is js xs ys) := do
    match is, js with
    | [], [] => return ⟨xs,ys,rfl,rfl,same⟩
    | i::is, j::js =>
      let r ← crossRole src ws valid v u old fresh i j format
      let result ← go is js (xs++[r.before]) (ys++[r.after]) (by simp [same,r.same])
      return ⟨result.before,result.after,by simp only [List.forIn_cons,PairedRuntime.roleStep,r.oldRead,bind,Except.bind,pure,Except.pure,result.oldRead],
        by simp only [List.forIn_cons,PairedRuntime.roleStep,r.newRead,bind,Except.bind,pure,Except.pure,result.newRead],result.same⟩
    | _, _ => throw "different number of DYNAMIC origins"
end CacheRoles
#print axioms CacheRoles.crossRoleList
