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

private theorem namesBind (v : View) (bs : ByteArray) layers addr counts pool
    (k : DeclaredSymbolNames → Except String α) :
    (symbolNames v bs layers addr counts pool >>= k) = (do
      let mut declared := #[]
      for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == addr) do
        declared := declared.push (← StoredRunpath.names v.format
          (← v.runtimeBytes (some layers) bs addr sym.file.len) pool)
      for count in bounds counts do
        if let some n := count then
          declared := declared.push (← StoredRunpath.names v.format
            (← v.runtimeBytes (some layers) bs addr (n*v.format.symbol.size)) pool)
      k declared) := by
  simp only [symbolNames,tableNames,bind_assoc,pure_bind]
  rfl

def acquireRuntimeStep (r : RuntimeRead src ws v layers origin) (roles : List PathNameRole) :
    Except String {next // runtimeStep v (emit src ws) layers origin roles = .ok (.yield next)} := do
  let ⟨hasSymbols⟩ ← demand (r.rows.any (fun row => row.1 == 6) = true) "runtime role lacks symbols"
  let ⟨before,live⟩ ← activeNames r
  let ⟨names,source⟩ ← marked (symbolNames v src layers live.addr live.counts before)
  have target := (symbolNames_eq live).symm.trans source
  let role : PathNameRole := ⟨r.extent,origin,layers,r.rows,r.pool,names,r.refs,live.counts.uses⟩
  return ⟨roles++[role],by
    have dim : (⟨r.extent.pos,r.extent.len⟩ : Span) = r.extent := by cases r.extent; rfl
    unfold runtimeStep
    simp only [r.dynamic,r.bounds,Array.getElem?_singleton,r.poolRead,
      hasSymbols,live.addrB,live.countB,bind,Except.bind,pure,Except.pure,↓reduceIte]
    by_cases bound : (bounds live.counts).any (fun n => n.any (· > 0)) = true
    · have stride := live.stride bound
      simp only [bounds] at bound
      simp only [bound,stride.2,need,beq_self_eq_true,↓reduceIte,pure,Except.pure]
      have h := namesBind v (emit src ws) layers live.addr live.counts r.pool
        (fun ns => do
          let refs ← pathRoleStrings r.pool r.rows
          pure (ForInStep.yield (roles++[⟨⟨r.extent.pos,r.extent.len⟩,origin,layers,r.rows,r.pool,ns,refs,live.counts.uses⟩])))
      simp only [bind,Except.bind,pure,Except.pure,bounds] at h
      rw [←h,target]
      simp only [r.strings,dim]
      rfl
    · simp only [bounds] at bound
      simp only [bound,Bool.false_eq_true,↓reduceIte]
      have h := namesBind v (emit src ws) layers live.addr live.counts r.pool
        (fun ns => do
          let refs ← pathRoleStrings r.pool r.rows
          pure (ForInStep.yield (roles++[⟨⟨r.extent.pos,r.extent.len⟩,origin,layers,r.rows,r.pool,ns,refs,live.counts.uses⟩])))
      simp only [bind,Except.bind,pure,Except.pure,bounds] at h
      rw [←h,target]
      simp only [r.strings,dim]
      rfl⟩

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
