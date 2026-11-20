import ProjectedRoles
import CountsForRows
import NameWalkDefs
import SelectedCollect
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname
namespace CacheRoles

/-- Only source-bound table/name cells and actual planned row coordinates are
used here; the cache-erased file is not read by this resource computation. -/
def activeNames (r : RuntimeRead src ws v layers origin) :
    Except String (ActiveRole v.format v src (emit src ws) layers r.rows r.rows r.pool r.pool) := do
  let ⟨addr,ha⟩ ← marked (dynamicValue r.rows 6 "ambiguous runtime symbols" "missing runtime symbols")
  let ⟨poolAddr,hp⟩ ← marked (dynamicValue r.rows 5 "runtime string-table coordinate" "missing tag")
  let ⟨poolLen,hn⟩ ← marked (dynamicValue r.rows 10 "runtime string-table coordinate" "missing tag")
  let ⟨area,backing⟩ ← marked (v.runtimeOrigin (some layers) src poolAddr poolLen)
  let ⟨samePool⟩ ← demand (area.bytes src = r.pool) "projected pool changed"
  let ⟨counts,found⟩ ← marked (v.runtimeNameCounts64 src layers r.rows)
  let ⟨frame⟩ ← countsForRows v src ws layers r.rows r.rows
  let stride := dynamicValue r.rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride"
  let ready ← (do
    if h : (bounds counts).any (fun n => n.any (· > 0)) then
      let ⟨value,hv⟩ ← marked stride
      let ⟨eq⟩ ← demand (value = v.format.symbol.size) "wrong symbol stride"
      return PLift.up (fun _ => And.intro (hv.trans (congrArg Except.ok eq)) (hv.trans (congrArg Except.ok eq)))
    else return PLift.up (fun yes => False.elim (h yes)) :
      Except String (PLift ((bounds counts).any (fun n => n.any (· > 0)) = true →
        stride = .ok v.format.symbol.size ∧ stride = .ok v.format.symbol.size)))
  have oldPool : v.runtimeBytes (some layers) src poolAddr poolLen = .ok r.pool :=
    (mappedBytes backing).trans (congrArg Except.ok samePool)
  have newPool : v.runtimeBytes (some layers) (emit src ws) poolAddr poolLen = .ok r.pool := by
    have target := r.poolRead
    simp only [View.mappedPool,hp,hn,bind,Except.bind] at target
    cases h : v.runtimeBytes (some layers) (emit src ws) poolAddr poolLen with
    | error e => simp only [h] at target; cases target
    | ok p =>
      have pair : poolAddr = r.poolAddr ∧ p = r.pool := by
        simpa only [h,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] using target
      exact congrArg Except.ok pair.2
  let nameAt (n : Nat) : Except String (PLift (Both Eq
      (tableNames v.format v src layers addr n r.pool)
      (tableNames v.format v (emit src ws) layers addr n r.pool))) := do
    let ⟨raw,seenRaw⟩ ← marked (v.runtimeBytes (some layers) src addr n)
    let ⟨names,seen⟩ ← marked (StoredRunpath.names v.format raw r.pool)
    let ⟨keep⟩ ← mappedNames v.format v src ws layers addr n poolAddr poolLen
    return ⟨⟨names,names,by simp only [tableNames,seenRaw,bind,Except.bind,seen],by
      simp only [newPool,oldPool,seenRaw,bind,Except.bind,seen] at keep
      exact keep,rfl⟩⟩
  let ⟨sections⟩ ← collect (fun (s : Section) => nameAt s.file.len)
    (v.sections.filter (fun s => s.kind == 11 && s.addr == addr)).toList
  let ⟨all⟩ ← collect (fun n => nameAt (n*v.format.symbol.size)) (bounds counts).reduceOption
  return ⟨addr,counts,ha,ha,found,frame.trans found,ready.down,
    fun s hs => sections s (by simpa using hs),
    fun n hn => all n (by simpa [List.reduceOption] using hn)⟩
end CacheRoles
#print axioms CacheRoles.activeNames
