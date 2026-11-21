import PublicRole
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
/-- Elect .dynamic and .dynstr by section name, check their SHT_DYNAMIC and
SHT_STRTAB types and the dynamic section’s sh_link, then read the counted bytes
at every active path row. PT_DYNAMIC and loader page choices have separate readers. -/
def countedPaths (b : ByteArray) (n : Nat) := (do
  let v ← view b
  let dyn ← v.section b ".dynamic"
  let pool ← v.section b ".dynstr"
  need (dyn.kind==6 && pool.kind==3 && v.sections[dyn.link]? == some pool) "inconsistent dynamic string-table link"
  let rs ← v.format.rows b dyn.file
  return (rs.filter fun (r : Row) => pathTag r.1).map fun r => (pool.file.bytes b).extract r.2 (r.2+n+1) : Except String (Array ByteArray))

/-- Counted storage promised to the package editor, including bytes after the first NUL. -/
abbrev CountedPathStorage (raw out : ByteArray) :=
  ∃ n, 0<n ∧ countedPaths out raw.size=.ok (Array.replicate n (raw.push 0))

/-- Requested ELF observations of the original and resulting file. -/
abbrev GrowthMeaning (src raw out : ByteArray) (force : Bool := true) :=
  (∃ refs, (do (← view src).dynamicStrings src)=.ok refs ∧
    (do (← view out).dynamicStrings out)=.ok (changedMode (if force then 15 else 29) refs (visibleText raw)) ∧
    (do runtimeStrings (← view out) out)=.ok (changedMode (if force then 15 else 29) refs (visibleText raw))) ∧
  CountedPathStorage raw out ∧
  retainMipsRoles src out (some (action raw force))=.ok () ∧
    (∃ values, mipsPathObjects src=.ok values ∧ mipsPathObjects out=.ok values) ∧
    (∃ values, mipsPathVersions src=.ok values ∧ mipsPathVersions out=.ok values) ∧
    retainRuntimeRelocations src out=.ok ()

abbrev FileMeaning (src raw : ByteArray) (page : Nat) (out : ByteArray) (force : Bool := true) :=
  setClassPath src raw force none page false=.ok out ∧ GrowthMeaning src raw out force

private theorem pathPresent (x : Ready src raw page force) : ∃ r∈x.early.rows, pathTag r.1=true := by
  apply Classical.byContradiction
  intro absent
  let rs := x.early.rows
  have none_ : (rs.zipIdx.filterMap fun (r,i) => if pathTag r.1 then some i else none)=#[] := by
    apply Array.filterMap_eq_empty_iff.mpr
    intro ⟨r,i⟩ mem
    have inside : r∈rs := Array.mem_of_getElem? (Array.mk_mem_zipIdx_iff_getElem?.mp mem)
    exact if_neg (fun h => absent ⟨r,inside,h⟩)
  have refused : uniqueIndex rs (fun (k,_) => k==15 || k==29) "active search path" =
      .error "expected one active search path" := by
    unfold uniqueIndex
    change (match rs.zipIdx.filterMap (fun (r,i) => if pathTag r.1 then some i else none) with
      | #[i] => pure i | _ => throw "expected one active search path")=_
    rw [none_]; rfl
  change uniqueIndex x.early.rows (fun r => r.1==15 || r.1==29) "active search path"=Except.error "expected one active search path" at refused
  have no := x.early.hi
  simp only [replacementRow,stringRow,refused,Option.isSome_none,Bool.false_eq_true,ite_false] at no
  cases no

private theorem copies {force : Bool} (bytes raw : ByteArray) (rows orig : Array Row) (addr size : Nat)
    (shape : rows=orig.map (pathRow bytes.size (if force then 15 else 29) addr size)) :
    ((rows.filter fun r => pathTag r.1).map fun r => (bytes++raw.push 0).extract r.2 (r.2+raw.size+1)) =
      Array.replicate (rows.filter fun r => pathTag r.1).size (raw.push 0) := by
  apply Array.map_eq_replicate_iff.mpr
  intro r mem
  obtain ⟨inRows,isPath⟩ := Array.mem_filter.mp mem
  rw [shape] at inRows
  obtain ⟨old,_,rfl⟩ := Array.mem_map.mp inRows
  by_cases yes : pathTag old.1=true
  · simpa only [pathRow,yes,ite_true] using tailBytes bytes raw
  · simp only [pathRow,if_neg yes] at isPath
    contradiction

set_option maxHeartbeats 800000 in
private theorem counted (x : Ready src raw page force) (edit : RowEdit x) (em : x.choice.plan.emit=.ok out) :
    ∃ n, 0<n ∧ countedPaths out raw.size=.ok (Array.replicate n (raw.push 0)) := by
  let p := x.choice.plan
  let es := extractWords p.operations.writes.toList
  let m := x.o.move x.b raw
  let w := projected x.o.v p es
  let bytes := x.o.pool.file.bytes x.b
  let row := pathRow bytes.size (if force then 15 else 29) m.addr m.file.len
  have shape : x.roles.rows=x.early.rows.map row := edit
  have parsed := fresh x.o.v p m es x.choice.profile x.roles.geometry em
  obtain ⟨i,old,ord⟩ := x.roles.dynamic.index
  have dy := named_at _ _ _ _ x.choice.profile x.roles.geometry em _ x.roles.names ".dynamic" i old ord
  obtain ⟨j,old',ord'⟩ := x.roles.strings.index
  have st := named_at _ _ _ _ x.choice.profile x.roles.geometry em _ x.roles.names ".dynstr" j old' ord'
  rw [parsed] at st dy
  change w.section out ".dynamic"=.ok x.o.dyn at dy
  change w.section out ".dynstr"=.ok x.roles.pool at st
  have decoded : w.format.rows out x.o.dyn.file=.ok x.roles.rows := activeRows p m es x.choice.profile em _ _ x.roles.active
  obtain ⟨_,ok,_,stored,_,_⟩ := image p m es x.choice.profile
  rw [em] at ok; cases ok
  have poolData : x.roles.pool.file.bytes out=bytes++raw.push 0 := by rw [x.roles.moved]; exact stored
  let paths := x.roles.rows.filter fun r => pathTag r.1
  refine ⟨paths.size,Array.size_filter_pos_iff.mpr ?_,?_⟩
  · obtain ⟨r,mem,present⟩ := pathPresent x
    refine ⟨row r,shape ▸ Array.mem_map_of_mem mem,?_⟩
    simp only [row,pathRow,present,ite_true]; cases force <;> rfl
  · unfold countedPaths
    rw [parsed]
    change (do let dyn : ClassView.Section ← w.section out ".dynamic"; let pool : ClassView.Section ← w.section out ".dynstr"
               need (dyn.kind==6 && pool.kind==3 && w.sections[dyn.link]? == some pool) "inconsistent dynamic string-table link"
               let rs : Array Row ← w.format.rows out dyn.file
               pure ((rs.filter fun (r : Row) => pathTag r.1).map fun (r : Row) => (pool.file.bytes out).extract r.2 (r.2+raw.size+1)))=_
    have typed : (x.o.dyn.kind==6 && x.roles.pool.kind==3 && w.sections[x.o.dyn.link]? == some x.roles.pool)=true := by
      have link : (w.sections[x.o.dyn.link]? == some x.roles.pool)=true := x.roles.linked.2.2
      rw [x.roles.linked.1,x.roles.linked.2.1,link]; rfl
    simp only [dy,st,typed,need,ite_true,decoded,bind,Except.bind,pure,Except.pure,poolData]
    apply congrArg Except.ok
    exact copies bytes raw _ x.early.rows m.addr m.file.len shape

/-- All runtime data returned on success is the resulting file. The contract
reopens the original and final files through their own declared names and rows. -/
def verifiedFile (src raw : ByteArray) (page : Nat) (force : Bool := true) :
    Except String {out // setClassPath src raw force none page false=.ok out ∧ GrowthMeaning src raw out force} := do
  let q ← qualifyPublic src raw page force
  let out := realize q
  return ⟨out.val,by
    obtain ⟨em,published,_,named,direct,roles,obEq,veEq,rel⟩ := out.property
    obtain ⟨objects,ob⟩ := q.sourceObjects
    obtain ⟨versions,ve⟩ := q.sourceVersions
    have old : (do (← view src).dynamicStrings src)=Except.ok q.early.refs := by
      rw [q.original]; exact q.early.strings
    refine ⟨published,?_⟩
    unfold GrowthMeaning
    simp only [SelectedOuter.objects_eq,SelectedOuter.versions_eq,SelectedOuter.retain_eq]
    exact ⟨⟨q.early.refs,old,named,direct⟩,counted q.toReady q.rowEdit em,roles,
      ⟨objects,ob,obEq.trans ob⟩,⟨versions,ve,veEq.trans ve⟩,rel⟩⟩
theorem admission (src raw : ByteArray) (page : Nat) (force : Bool := true) :
    (verifiedFile src raw page force).map (fun _ => ())=(qualifyPublic src raw page force).map (fun _ => ()) := by
  unfold verifiedFile
  cases qualifyPublic src raw page force <;> rfl
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.verifiedFile
