import OldRole
import PlainExact
open Patchelf.Elf ClassView StoredNeeded NeededReplacement CacheProtected VersionWord.Joint ClassView.NeededRoleRows
namespace MixedStorage
set_option linter.unusedSimpArgs false
private theorem failedMirror (read : v.mappedStringTable src layers origin = .ok (rows,address,strings))
    (different : (rows == active) = false) :
    mirrorPath v src ordinary text pool active span i layers (origin::os) none = .error "distinct runtime DYNAMIC rows require another placement" := by
  have ne : rows ≠ active := by intro eq; simp [eq] at different
  simp [ne,mirrorPath,List.forIn_cons,read,different,need,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
private theorem emptyStored (h : originalIndexWords v src text tag dyn oldSite ls os needed cell rs #[] #[] = .ok none) :
    storedPathIndices v src text tag dyn oldSite ls os needed cell rs #[] #[] = .ok none := by
  rw [storedPathIndices_schedule,h]; rfl
set_option linter.unusedSimpArgs false
private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem errBind (e : String) (k : α → Except String β) : (Except.error e >>= k) = .error e := rfl
set_option maxHeartbeats 950000
def refusedBody (src text : ByteArray) (a : FittedInput) : Except String (PLift
    (∀ page, ∃ e, fittedBody src text page none a = .error e)) := do
  let ⟨(_,tables),raw⟩ ← record (observeRelocationSites src fun _ _ _ sites => sites)
  let ls := (a.v.i386Pages src).getD []
  let ⟨origins,sched⟩ ← record (a.v.i386ProgramOrigins src ls)
  let o::os := origins | throw "no fitted program roles"
  let ⟨(rows,addr,pool),read⟩ ← record (a.v.mappedStringTable src ls o)
  let ⟨idx,ir⟩ ← record (originalIndexWords a.v src text a.tag a.dyn
    (some ⟨a.v.format.dynamic.locate .value (a.dyn.file.pos+a.i*a.v.format.dynamic.size),⟨a.pool.file.bytes src⟩,a.start,none⟩)
    ls (o::os) none (some (a.v.format.dynamic.locate .tag (a.dyn.file.pos+a.i*a.v.format.dynamic.size))) [] #[] #[])
  let none := idx | throw "ordinary SET has an available stored index"
  let ⟨diff⟩ ← unchangedRole src text a
  let ⟨values⟩ ← needProof (a.sharedString = false ∧ a.alternatives = true ∧ a.oldTag = a.tag ∧
    tables.flatten = #[] ∧ ls.isEmpty = false ∧ (rows == a.active) = false ∧ StringTable.findNullFrom text 0 0 = none)
    "source outside stored and mirrored path exclusion"
  return ⟨by
    intro page
    obtain ⟨share,alt,tag,empty,nonempty,other,plain⟩ := values
    have mirrored := fun ordinary => failedMirror (ordinary := ordinary) (text := text) (pool := a.pool.file.bytes src) (span := a.window) (i := a.start) (os := os) read other
    have unassigned := emptyStored ir
    have bad : ((a.v.stringRoles (rewritePathRange src a.window.pos (a.window.pos+a.old.size) text)).toOption ==
        some (a.roles.map (setPathRefs a.tag (some text)))) = false := by
      simpa only [bne,Bool.not_eq_true'] using diff
    dsimp only [ls] at nonempty sched mirrored unassigned
    have bad' : ((a.v.stringRoles (rewritePathRange src a.window.pos (a.window.pos+a.old.size) text)).toOption ==
        some (a.roles.map (fun rows => rows.map fun (k,val) => if pathTag k then (a.tag,text) else (k,val)))) = false := bad
    cases wr : a.writable
    all_goals refine ⟨if a.writable then "distinct runtime DYNAMIC rows require another placement" else "no compatible stored index and path bytes are shared or too short",?_⟩
    all_goals unfold fittedBody
    all_goals simp only [share,alt,Bool.false_eq_true,ite_false,if_true,raw,okBind,empty,
      Array.all_empty,Array.flatten_empty,Array.filterMap_empty,Array.toList_empty,List.map_nil,
      nonempty,sched,Option.isSome_none,tag,beq_self_eq_true,Bool.or_false,wr,Bool.true_and,Bool.true_or,
      Bool.and_true,Bool.false_and,Bool.and_false,bad',plain,requestedCString,unassigned,mirrored,
      pure_bind,errBind,need,pure,Except.pure,List.isEmpty_cons,Bool.not_false,Bool.not_true]
    all_goals rfl⟩
end MixedStorage
