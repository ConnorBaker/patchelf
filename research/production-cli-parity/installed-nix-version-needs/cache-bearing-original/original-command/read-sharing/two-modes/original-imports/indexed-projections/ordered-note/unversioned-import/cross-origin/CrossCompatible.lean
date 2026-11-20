import CrossAcquire
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open ResolutionCache ResolutionCache.Phases
open Patchelf.Research Soname
namespace CacheRoles
def crossNamesFixed (src : ByteArray) (ws : Words) (v u : View) (old fresh : List LoadPages)
    (f : Format) (addr len poolAddr poolLen : Nat) : Except String (PLift ((do
      let t ← v.runtimeBytes (some old) src addr len
      let p ← v.runtimeBytes (some old) src poolAddr poolLen
      StoredRunpath.names f t p) = (do
      let t ← u.runtimeBytes (some fresh) (emit src ws) addr len
      let p ← u.runtimeBytes (some fresh) (emit src ws) poolAddr poolLen
      StoredRunpath.names f t p))) := do
  if empty : len = 0 then
    let ⟨b,oldRead⟩ ← marked (v.runtimeBytes (some old) src addr 0)
    let ⟨c,newRead⟩ ← marked (u.runtimeBytes (some fresh) src addr 0)
    let ⟨_,oldPool⟩ ← marked (v.runtimeOrigin (some old) src poolAddr poolLen)
    let ⟨_,newPool⟩ ← marked (u.runtimeOrigin (some fresh) src poolAddr poolLen)
    return ⟨by
      subst len
      rw [runtimeEmpty,oldRead,newRead,emptyOutput oldRead,emptyOutput newRead,
        mappedBytes oldPool,mappedBytes ((sameOrigin u src ws ..).trans newPool)]
      simp [bind,Except.bind,StoredRunpath.names,pure,Except.pure,Array.mapM_eq_mapM_toList]⟩
  let ⟨table,tableOld⟩ ← marked (v.runtimeOrigin (some old) src addr len)
  let ⟨tableNext,tableNew⟩ ← marked (u.runtimeOrigin (some fresh) src addr len)
  let ⟨pool,poolOld⟩ ← marked (v.runtimeOrigin (some old) src poolAddr poolLen)
  let ⟨poolNext,poolNew⟩ ← marked (u.runtimeOrigin (some fresh) src poolAddr poolLen)
  let ⟨same⟩ ← demand (tableNext = table ∧ poolNext = pool) "name windows change physical owner"
  let ⟨kept⟩ ← sourceNames f src ws table pool
  return ⟨by
    rw [same.1] at tableNew
    rw [same.2] at poolNew
    rw [mappedBytes tableOld,mappedBytes poolOld,
      mappedBytes ((sameOrigin u src ws ..).trans tableNew),
      mappedBytes ((sameOrigin u src ws ..).trans poolNew)]
    exact kept.symm⟩

def crossSymbolSourceFixed (src : ByteArray) (ws : Words) (v u : View) (old fresh : List LoadPages)
    (addr : Nat) (counts : RuntimeNameCounts64) (poolAddr poolLen : Nat) (format : u.format = v.format) :
    Except String (SymbolPair src ws v u old fresh addr counts poolAddr poolLen) := do
  let lens := fun v : View => (v.sections.filter (fun s => s.kind == 11 && s.addr == addr)).map (·.file.len)
  let ⟨lengths⟩ ← demand (lens v = lens u) "elected symbol length order changed"
  let ⟨pool,oldPool⟩ ← marked (v.runtimeOrigin (some old) src poolAddr poolLen)
  let ⟨other,nextPool⟩ ← marked (u.runtimeOrigin (some fresh) src poolAddr poolLen)
  let ⟨same⟩ ← demand (other = pool) "symbol pool changes physical owner"
  let ⟨after,poolBytes⟩ ← originalSpan src ws pool
  let bounded := (bounds counts).filterMap fun n => n.map (·*v.format.symbol.size)
  let ⟨reads⟩ ← VersionSupport.allFacts
    (fun n => crossNamesFixed src ws v u old fresh v.format addr n poolAddr poolLen)
    ((lens v).toList ++ bounded)
  have a := mappedBytes oldPool
  have b : u.runtimeBytes (some fresh) (emit src ws) poolAddr poolLen = .ok after := by
    rw [same] at nextPool
    exact (mappedBytes ((sameOrigin u src ws ..).trans nextPool)).trans (congrArg Except.ok poolBytes)
  return ⟨pool.bytes src,after,a,b,by
    apply symbolNames_cross v u src (emit src ws) old fresh addr counts _ _ lengths ?_ format
    intro n hn
    have member : n ∈ (lens v).toList ++ bounded := by
      rcases hn with h|⟨k,hk,rfl⟩
      · exact List.mem_append_left _ h
      · apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨some k,hk,rfl⟩
    have h := reads n member
    simp only [a,b,format,tableNames,bind,Except.bind] at h ⊢
    exact h⟩

private theorem role_readFixed (v : View) (bs : ByteArray) layers origin (e : Span) rows poolAddr pool addr counts names refs
    (dynamic : v.mappedDynamic bs layers origin = .ok (e.pos,rows))
    (extent : v.dynamicExtents bs origin = #[e])
    (poolRead : v.mappedPool bs layers rows = .ok (poolAddr,pool))
    (has : rows.any (fun r => r.1 == 6) = true)
    (symbols : dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols" = .ok addr)
    (number : v.runtimeNameCounts64 bs layers rows = .ok counts)
    (stride : (bounds counts).any (fun n => n.any (· > 0)) = true →
      dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride" = .ok v.format.symbol.size)
    (named : symbolNames v bs layers addr counts pool = .ok names)
    (strings : pathRoleStrings pool rows = .ok refs) :
    runtimeRole v bs layers origin = .ok ⟨e,origin,layers,rows,pool,names,refs,counts.uses⟩ := by
  have shape : (⟨e.pos,e.len⟩ : Span) = e := by cases e; rfl
  by_cases bound : (bounds counts).any (fun n => n.any (· > 0)) = true
  · simp [runtimeRole,dynamic,extent,poolRead,has,symbols,number,bound,stride bound,named,strings,shape,need,bind,Except.bind,pure,Except.pure]
  · simp [runtimeRole,dynamic,extent,poolRead,has,symbols,number,bound,named,strings,shape,bind,Except.bind,pure,Except.pure]


def crossRoleFixed (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v u : View)
    (old fresh : List LoadPages) (i j : Nat) (format : u.format = v.format) :
    Except String (RolePair src ws v u old fresh i j) := do
  let ext := v.dynamicExtents src i
  let some e := ext[0]? | throw "missing source role extent"
  let ⟨one⟩ ← demand (ext = #[e] ∧ extents src ws u j = #[e]) "source DYNAMIC geometry differs"
  let ⟨rows,scan⟩ ← marked (v.activeRuntimeRows src e.pos e.len (some old))
  let ⟨active⟩ ← crossActive src ws v u old fresh e.pos e.len format
  let ⟨has⟩ ← demand (rows.any (fun r => r.1 == 6) = true) "source role lacks symbols"
  let ⟨addr,symbols⟩ ← marked (dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols")
  let ⟨counts,number⟩ ← marked (v.runtimeNameCounts64 src old rows)
  let ⟨numbers⟩ ← crossCountsResource src ws v u old fresh rows format
  let ⟨strideValue,strideRead⟩ ← marked (dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride")
  let ⟨strideEq⟩ ← demand (strideValue = v.format.symbol.size) "source symbol stride differs"
  have stride := strideRead.trans (congrArg Except.ok strideEq)
  let ⟨poolAddr,ha⟩ ← marked (dynamicValue rows 5 "runtime string-table coordinate" "missing tag")
  let ⟨poolLen,hn⟩ ← marked (dynamicValue rows 10 "runtime string-table coordinate" "missing tag")
  let pair ← crossSymbolSourceFixed src ws v u old fresh addr counts poolAddr poolLen format
  let ⟨names,named⟩ ← marked (symbolNames v src old addr counts pair.before)
  let ⟨refs,strings⟩ ← marked (pathRoleStrings pair.before rows)
  let ⟨sameStrings⟩ ← crossStrings src ws v u old fresh rows
  have oldPool : v.mappedPool src old rows = .ok (poolAddr,pair.before) := by
    simp only [View.mappedPool,ha,hn,pair.oldPool,bind,Except.bind,pure,Except.pure]
  have newPool : u.mappedPool (emit src ws) fresh rows = .ok (poolAddr,pair.after) := by
    simp only [View.mappedPool,ha,hn,pair.newPool,bind,Except.bind,pure,Except.pure]
  have freshStrings : pathRoleStrings pair.after rows = .ok refs := by
    simp only [oldPool,newPool,bind,Except.bind] at sameStrings
    exact sameStrings.symm.trans strings
  have oldDynamic : v.mappedDynamic src old i = .ok (e.pos,rows) := by
    change v.readDynamicExtent src (some old) (v.dynamicExtents src i) _ = _
    have oldExtent : v.dynamicExtents src i = #[e] := one.1
    rw [oldExtent]
    change (do let rs ← v.activeRuntimeRows src e.pos e.len (some old); pure (e.pos,rs)) = _
    rw [scan]; rfl
  have newExtent := (extents_emitted valid u j).trans one.2
  have newDynamic : u.mappedDynamic (emit src ws) fresh j = .ok (e.pos,rows) := by
    change u.readDynamicExtent (emit src ws) (some fresh) (u.dynamicExtents (emit src ws) j) _ = _
    rw [newExtent]
    change (do let rs ← u.activeRuntimeRows (emit src ws) e.pos e.len (some fresh); pure (e.pos,rs)) = _
    rw [←active,scan]; rfl
  return ⟨⟨e,i,old,rows,pair.before,names,refs,counts.uses⟩,
    ⟨e,j,fresh,rows,pair.after,names,refs,counts.uses⟩,
    role_readFixed v src old i e rows poolAddr pair.before addr counts names refs oldDynamic one.1 oldPool has symbols number (fun _ => stride) named strings,
    role_readFixed u (emit src ws) fresh j e rows poolAddr pair.after addr counts names refs newDynamic newExtent newPool has symbols
      (numbers.symm.trans number) (fun _ => by simpa only [format] using stride) (pair.names.symm.trans named) freshStrings,rfl⟩

def crossRoleListFixed (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v u : View)
    (old fresh : List LoadPages) (is js : List Nat) (format : u.format = v.format) :
    Except String (RoleLists v u src ws old fresh is js [] []) :=
  go is js [] [] rfl
where
  go (is js : List Nat) (xs ys : List PathNameRole) (same : xs.map roleMeaning = ys.map roleMeaning) :
      Except String (RoleLists v u src ws old fresh is js xs ys) := do
    match is, js with
    | [], [] => return ⟨xs,ys,rfl,rfl,same⟩
    | i::is, j::js =>
      let r ← crossRoleFixed src ws valid v u old fresh i j format
      let result ← go is js (xs++[r.before]) (ys++[r.after]) (by simp [same,r.same])
      return ⟨result.before,result.after,by simp only [List.forIn_cons,PairedRuntime.roleStep,r.oldRead,bind,Except.bind,pure,Except.pure,result.oldRead],
        by simp only [List.forIn_cons,PairedRuntime.roleStep,r.newRead,bind,Except.bind,pure,Except.pure,result.newRead],result.same⟩
    | _, _ => throw "different number of DYNAMIC origins"

def crossWorldsFixed (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v u : View)
    (is js : List World) (format : u.format = v.format) :
    Except String (WorldLists v u src ws is js [] []) := go is js [] [] rfl
where
  go (is js : List World) (xs ys : Worlds) (same : xs.map worldMeaning = ys.map worldMeaning) :
      Except String (WorldLists v u src ws is js xs ys) := do
    match is, js with
    | [], [] => return ⟨xs,ys,rfl,rfl,same⟩
    | i::is, j::js =>
      let ⟨page⟩ ← demand (i.1 = j.1) "different runtime page-role order"
      let r ← crossRoleListFixed src ws valid v u i.2.1 j.2.1 i.2.2 j.2.2 format
      let result ← go is js (xs++[(i.1,r.before)]) (ys++[(j.1,r.after)]) (by
        simp only [List.map_append,List.map_singleton]
        rw [same]
        have pair : worldMeaning (i.1,r.before) = worldMeaning (j.1,r.after) := by
          simp only [worldMeaning,page,r.same]
        rw [pair])
      return ⟨result.before,result.after,by
        simp only [List.forIn_cons,worldStep,r.oldRead,bind,Except.bind,pure,Except.pure,result.oldRead],by
        simp only [List.forIn_cons,worldStep,r.newRead,bind,Except.bind,pure,Except.pure,result.newRead],result.same⟩
    | _, _ => throw "different number of runtime worlds"

def crossSourceFixed (a : Ready src e) : Except String (SourcePair a) := do
  let v := a.old
  let u := a.v
  let ws := a.x.val
  let ⟨format⟩ ← demand (u.format=v.format) "cache erase changed format"
  let ⟨f,identified⟩ ← marked (identify (src.extract 0 16))
  let ⟨fmt⟩ ← demand (f.wide=v.format.wide ∧ f.msb=v.format.msb) "inconsistent original format"
  have fmtEq : f=v.format := by cases f; cases ef : v.format; simp_all
  let ⟨identLicense⟩ ← demand (Licensed src ws [⟨0,16⟩]) "changed ELF identity"
  let ⟨active⟩ ← demand (NameWalk.active v.format src=false) "inactive original name reader"
  let inactive := !(u.format.wide && !u.format.msb) || src.size<u.format.header.size ||
    Projection.field src ws u.format u.format.header 0 .machine != 183 ||
    Projection.field src ws u.format u.format.header 0 .kind != 3
  let ⟨targetActive⟩ ← demand (inactive=false) "inactive projected name reader"
  let ⟨hasOld⟩ ← demand (v.segments.any (·.kind == 2)=true) "no original DYNAMIC"
  let ⟨hasNew⟩ ← demand (u.segments.any (·.kind == 2)=true) "no projected DYNAMIC"
  let sections ← crossLinkedLists src ws v u format
  let ⟨oldWorlds,oldWorldRead⟩ ← marked (phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both)
  let ⟨newWorlds,newWorldRead⟩ ← marked (CacheRoles.worlds src ws u)
  let roles ← crossWorldsFixed src ws a.valid v u oldWorlds newWorlds format
  let before : PathNameSource := ⟨v,sections.result.snd,sections.result.fst,roles.before⟩
  let after : PathNameSource := ⟨u,sections.result.snd,sections.result.fst,roles.after⟩
  have oldId : identify (src.extract 0 16)=.ok v.format := identified.trans (congrArg Except.ok fmtEq)
  have idOut : identify ((emit src ws).extract 0 16)=.ok u.format := by
    have frame := emit_read identLicense (s := ⟨0,16⟩) (by simp)
    change (emit src ws).extract 0 16=src.extract 0 16 at frame
    rw [frame,format]
    exact oldId
  have activeOut : NameWalk.active u.format (emit src ws)=false := by
    unfold NameWalk.active
    rw [emit_size,Projection.field_eq a.valid,Projection.field_eq a.valid]
    exact targetActive
  let same := semantics roles.same
  return ⟨before,after,
    readSource oldId active a.source hasOld (by simpa only [Array.forIn_toList] using sections.oldRead) oldWorldRead roles.oldRead,
    readSource idOut activeOut a.realize.2.1 hasNew (by simpa only [Array.forIn_toList] using sections.newRead)
      ((worlds_emitted a.valid u).trans newWorldRead) roles.newRead,
    rfl,rfl,same.1,same.2⟩

end CacheRoles
#print axioms CacheRoles.crossSourceFixed
