import CrossRoleList
open Patchelf.Elf ClassView StoredNeeded NameWalk
open Patchelf.Research Soname
namespace CacheRoles

def worldMeaning (w : Nat × List PathNameRole) := (w.1,w.2.map roleMeaning)

structure WorldLists (v u : View) (src : ByteArray) (ws : Words)
    (is js : List World) (xs ys : Worlds) where
  before : Worlds
  after : Worlds
  oldRead : forIn is xs (worldStep v src) = .ok before
  newRead : forIn js ys (worldStep u (emit src ws)) = .ok after
  same : before.map worldMeaning = after.map worldMeaning

def crossWorlds (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v u : View)
    (is js : List World) (format : u.format = v.format) :
    Except String (WorldLists v u src ws is js [] []) := go is js [] [] rfl
where
  go (is js : List World) (xs ys : Worlds) (same : xs.map worldMeaning = ys.map worldMeaning) :
      Except String (WorldLists v u src ws is js xs ys) := do
    match is, js with
    | [], [] => return ⟨xs,ys,rfl,rfl,same⟩
    | i::is, j::js =>
      let ⟨page⟩ ← demand (i.1 = j.1) "different runtime page-role order"
      let r ← crossRoleList src ws valid v u i.2.1 j.2.1 i.2.2 j.2.2 format
      let result ← go is js (xs++[(i.1,r.before)]) (ys++[(j.1,r.after)]) (by
        simp only [List.map_append,List.map_singleton]
        rw [same]
        have pair : worldMeaning (i.1,r.before) = worldMeaning (j.1,r.after) := by
          simp only [worldMeaning,page,r.same]
        rw [pair])
      return ⟨result.before,result.after,by
        simp only [List.forIn_cons,worldStep,PathNameSource.worldStep,r.oldRead,bind,Except.bind,pure,Except.pure,result.oldRead],by
        simp only [List.forIn_cons,worldStep,PathNameSource.worldStep,r.newRead,bind,Except.bind,pure,Except.pure,result.newRead],result.same⟩
    | _, _ => throw "different number of runtime worlds"
end CacheRoles
#print axioms CacheRoles.crossWorlds
