import ProjectedNames
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname
namespace CacheRoles

def symbolNames (v : View) (bs : ByteArray) (layers : List LoadPages) (addr : Nat)
    (counts : RuntimeNameCounts64) (pool : ByteArray) : Except String DeclaredSymbolNames := do
  let mut declared := #[]
  for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == addr) do
    declared := declared.push (← tableNames v.format v bs layers addr sym.file.len pool)
  for count in bounds counts do
    if let some n := count then
      declared := declared.push (← tableNames v.format v bs layers addr (n*v.format.symbol.size) pool)
  return declared

theorem symbolNames_eq {v : View} {a b before after : ByteArray} {layers : List LoadPages}
    {rows : Array (Nat × Nat)} (live : ActiveRole v.format v a b layers rows rows before after) :
    symbolNames v a layers live.addr live.counts before =
      symbolNames v b layers live.addr live.counts after := by
  have pair : Both Eq (symbolNames v a layers live.addr live.counts before)
      (symbolNames v b layers live.addr live.counts after) := by
    unfold symbolNames
    apply bindBoth Eq
    · rw [←Array.forIn_toList,←Array.forIn_toList]
      apply loop Eq _ ?_ rfl
      intro sec mem x y eq
      subst y
      rcases live.sect sec (by simpa using mem) with ⟨ns,_,old,fresh,rfl⟩
      exact ⟨x.push ns,x.push ns,by simp [old,bind,Except.bind,pure,Except.pure],
        by simp [fresh,bind,Except.bind,pure,Except.pure],rfl⟩
    · intro x y eq
      subst y
      apply bindBoth Eq
      · apply loop Eq _ ?_ rfl
        intro count mem p q eq
        subst q
        cases count with
        | none => exact ⟨p,p,rfl,rfl,rfl⟩
        | some n =>
          rcases live.bound n mem with ⟨ns,_,old,fresh,rfl⟩
          exact ⟨p.push ns,p.push ns,by simp [old,bind,Except.bind,pure,Except.pure],
            by simp [fresh,bind,Except.bind,pure,Except.pure],rfl⟩
      · intro p q eq
        subst q
        exact ⟨p,p,rfl,rfl,rfl⟩
  rcases pair with ⟨x,_,old,fresh,rfl⟩
  exact old.trans fresh.symm

/-- The literal runtime-role body in pathNameSource, with its name loops named. -/
def runtimeRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) :
    Except String PathNameRole := do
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
    if (bounds counts).any (fun n => n.any (· > 0)) then
      need ((← dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride") == v.format.symbol.size)
        "runtime symbol stride differs"
    declared := ← symbolNames v bs layers symAddr counts pool
  return ⟨⟨addr,extent.len⟩,origin,layers,rows,pool,declared,← pathRoleStrings pool rows,uses⟩

def acquireRole (r : RuntimeRead src ws v layers origin) :
    Except String {role : PathNameRole // runtimeRole v (emit src ws) layers origin = .ok role} := do
  let ⟨hasSymbols⟩ ← demand (r.rows.any (fun row => row.1 == 6) = true) "runtime role lacks symbols"
  let ⟨before,live⟩ ← activeNames r
  let ⟨names,source⟩ ← marked (symbolNames v src layers live.addr live.counts before)
  have target := (symbolNames_eq live).symm.trans source
  let role : PathNameRole := ⟨r.extent,origin,layers,r.rows,r.pool,names,r.refs,live.counts.uses⟩
  return ⟨role,by
    have dim : (⟨r.extent.pos,r.extent.len⟩ : Span) = r.extent := by cases r.extent; rfl
    by_cases bound : (bounds live.counts).any (fun n => n.any (· > 0)) = true
    · have stride := live.stride bound
      simp [runtimeRole,r.dynamic,r.bounds,r.poolRead,hasSymbols,live.addrB,live.countB,
        bound,stride.2,target,r.strings,role,dim,need,bind,Except.bind,pure,Except.pure]
    · simp [runtimeRole,r.dynamic,r.bounds,r.poolRead,hasSymbols,live.addrB,live.countB,
        bound,target,r.strings,role,dim,bind,Except.bind,pure,Except.pure]⟩

end CacheRoles
#print axioms CacheRoles.symbolNames_eq
#print axioms CacheRoles.acquireRole
