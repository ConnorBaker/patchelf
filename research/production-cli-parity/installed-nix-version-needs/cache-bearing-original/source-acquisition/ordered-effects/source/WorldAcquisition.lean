import SourceLoop
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname
namespace CacheRoles

def runtimeStep (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat)
    (roles : List PathNameRole) : Except String (ForInStep (List PathNameRole)) := do
  let (addr,rows) ← v.mappedDynamic bs layers origin
  let extents := v.dynamicExtents bs origin
  let some extent := extents[0]? | throw "missing runtime DYNAMIC extent"
  let (_,pool) ← v.mappedPool bs layers rows
  let mut declared := #[]
  let mut uses := #[]
  if rows.any (fun row => row.1 == 6) then
    let symAddr ← dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols"
    let counts ← v.runtimeNameCounts64 bs layers rows
    uses := counts.uses
    let bounds := [counts.sysvDeclared,counts.sysvExports,counts.gnuExports,some counts.rela,some counts.jmprel]
    if bounds.any (fun n => n.any (· > 0)) then
      need ((← dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride") == v.format.symbol.size)
        "runtime symbol stride differs"
    for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == symAddr) do
      declared := declared.push (← StoredRunpath.names v.format
        (← v.runtimeBytes (some layers) bs symAddr sym.file.len) pool)
    for count in bounds do
      if let some n := count then
        declared := declared.push (← StoredRunpath.names v.format
          (← v.runtimeBytes (some layers) bs symAddr (n*v.format.symbol.size)) pool)
  return .yield (roles ++ [⟨⟨addr,extent.len⟩,origin,layers,rows,pool,declared,← pathRoleStrings pool rows,uses⟩])

private theorem bindIf (p : Prop) [Decidable p] (x y : Except String α) (k : α → Except String β) :
    ((if p then x else y) >>= k) = if p then x >>= k else y >>= k := by split <;> rfl

theorem runtimeStep_role (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat)
    (roles : List PathNameRole) :
    runtimeStep v bs layers origin roles = (do
      let role ← runtimeRole v bs layers origin
      return .yield (roles++[role])) := by
  cases extent : (v.dynamicExtents bs origin)[0]? <;>
    simp only [extent,runtimeStep,runtimeRole,symbolNames,tableNames,bounds,
      bind_assoc,pure_bind,bind_pure,bindIf] <;> rfl

def acquireRuntimeStep (r : RuntimeRead src ws v layers origin) (roles : List PathNameRole) :
    Except String {next // runtimeStep v (emit src ws) layers origin roles = .ok (.yield next)} := do
  let ⟨role,found⟩ ← acquireRole r
  return ⟨roles++[role],by rw [runtimeStep_role,found]; rfl⟩

def worldStep (v : View) (bs : ByteArray) (w : World) (worlds : Worlds) :
    Except String (ForInStep Worlds) := do
  let roles ← forIn w.2.2 [] (runtimeStep v bs w.2.1)
  return .yield (worlds++[(w.1,roles)])

def acquireWorldStep (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (v : View) (w : World) (worlds : Worlds) :
    Except String {next // worldStep v (emit src ws) w worlds = .ok (.yield next)} := do
  let resource (origin : Nat) (roles : List PathNameRole) := do
    let ⟨original,_⟩ ← marked (v.mappedDynamic src w.2.1 origin)
    let r ← runtimeRead src ws valid v w.2.1 origin original.2.size
    acquireRuntimeStep r roles
  let ⟨roles,seen⟩ ← sourceLoop (runtimeStep v (emit src ws) w.2.1) resource w.2.2 []
  return ⟨worlds++[(w.1,roles)],by
    simp only [worldStep,seen,bind,Except.bind,pure,Except.pure]⟩

end CacheRoles
#print axioms CacheRoles.acquireRuntimeStep
