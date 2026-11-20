import SourceLoop
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname
namespace CacheRoles

abbrev runtimeStep (v : View) := PathNameSource.runtimeStep v.format v
abbrev worldStep (v : View) := PathNameSource.worldStep v.format v

private theorem bindIf (p : Prop) [Decidable p] (x y : Except String α) (k : α → Except String β) :
    ((if p then x else y) >>= k) = if p then x >>= k else y >>= k := by split <;> rfl

theorem runtimeStep_role (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat)
    (roles : List PathNameRole) :
    runtimeStep v bs layers origin roles = (do
      let role ← runtimeRole v bs layers origin
      return .yield (roles++[role])) := by
  cases extent : (v.dynamicExtents bs origin)[0]? <;>
    simp only [extent,runtimeStep,PathNameSource.runtimeStep,runtimeRole,symbolNames,tableNames,bounds,
      bind_assoc,pure_bind,bind_pure,bindIf] <;> rfl

def acquireRuntimeStep (r : RuntimeRead src ws v layers origin) (roles : List PathNameRole) :
    Except String {next // runtimeStep v (emit src ws) layers origin roles = .ok (.yield next)} := do
  let ⟨role,found⟩ ← acquireRole r
  return ⟨roles++[role],by rw [runtimeStep_role,found]; rfl⟩

def acquireWorldStep (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (v : View) (w : World) (worlds : Worlds) :
    Except String {next // worldStep v (emit src ws) w worlds = .ok (.yield next)} := do
  let resource (origin : Nat) (roles : List PathNameRole) := do
    let ⟨original,_⟩ ← marked (v.mappedDynamic src w.2.1 origin)
    let r ← runtimeRead src ws valid v w.2.1 origin original.2.size
    acquireRuntimeStep r roles
  let ⟨roles,seen⟩ ← sourceLoop (runtimeStep v (emit src ws) w.2.1) resource w.2.2 []
  return ⟨worlds++[(w.1,roles)],by
    simp only [worldStep,PathNameSource.worldStep,seen,bind,Except.bind,pure,Except.pure]⟩

end CacheRoles
#print axioms CacheRoles.acquireRuntimeStep
