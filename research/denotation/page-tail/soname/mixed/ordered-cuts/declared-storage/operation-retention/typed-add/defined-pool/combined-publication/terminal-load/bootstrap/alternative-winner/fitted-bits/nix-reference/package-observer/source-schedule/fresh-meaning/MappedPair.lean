import MappedGroups
import Preparation
open Patchelf Elf ClassView StoredNeeded StoredMeaning
namespace StoredMapped
def fields (v : View) (o : Nat) := (List.range v.segments.size).flatMap fun i =>
  ([.kind,.address,.fileSize] : List Slot).map (v.format.program.locate · (o+i*v.format.program.size))

theorem extents_eq (h : Licensed src ws (fields v o)) :
    v.dynamicExtents (emit src ws) o=v.dynamicExtents src o := by
  apply Array.toList_inj.mp
  simp only [View.dynamicExtents,Array.toList_filterMap,Array.toList_range]
  have congr {xs : List Nat} {f g : Nat → Option Span} (eq : ∀ i ∈ xs, f i=g i) : xs.filterMap f=xs.filterMap g := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filterMap_cons,eq x (by simp),ih (fun i hi => eq i (by simp [hi]))]
  apply congr
  intro i hi
  have each (k : Slot) (hk : k∈([.kind,.address,.fileSize] : List Slot)) :
      v.format.field (emit src ws) v.format.program (o+i*v.format.program.size) k=
      v.format.field src v.format.program (o+i*v.format.program.size) k := by
    apply DormantFrame.read_licensed _ _ _ h
    exact List.mem_flatMap.mpr ⟨i,by simpa using hi,List.mem_map_of_mem hk⟩
  simp only [each .kind (by simp),each .address (by simp),each .fileSize (by simp)]

private theorem dynamic_eq {v : View} {d : Span} (es : v.dynamicExtents b o=#[d]) (origin : v.runtimeOrigin (some ls) b d.pos
      (d.len/v.format.dynamic.size*v.format.dynamic.size)=.ok area) (read : v.format.rows b area=.ok rs) :
    v.mappedDynamic b ls o=.ok (d.pos,rs) := by
  unfold View.mappedDynamic View.readDynamicExtent
  rw [es]
  change (do let r ← v.activeRuntimeRows b d.pos d.len (some ls);pure (d.pos,r))=_
  simp [View.activeRuntimeRows,origin,read,bind,Except.bind,pure,Except.pure]

private theorem pool_eq {v : View} {p : Span} (addr : dynamicValue rs 5 "runtime string-table coordinate" "missing tag"=.ok a)
    (len : dynamicValue rs 10 "runtime string-table coordinate" "missing tag"=.ok n)
    (o : v.runtimeOrigin (some ls) b a n=.ok p) : v.mappedPool b ls rs=.ok (a,p.bytes b) := by
  simp [View.mappedPool,View.runtimeBytes,addr,len,o,bind,Except.bind,pure,Except.pure]

abbrev Pair (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View) (ls : List LoadPages) (o : Nat) :=
  {p : PathNameRole × PathNameRole //
    mappedRole v v.format src ls o=.ok p.1 ∧ mappedRole v v.format (emit src ws) ls o=.ok p.2 ∧
    StoredPreflight.roleKey p.2=StoredPreflight.roleKey p.1 ∧ p.2.symbols=p.1.symbols ∧
    observePathRole p.2.strings=StoredSections.requested raw p.1.strings}

def fromOriginal (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View) (ls : List LoadPages) (o : Nat)
    (counts : (rows : Rows) → (i : Nat) → E (CountPair src ws v ls rows i)) : E (Pair src ws raw v ls o) := do
  let ⟨ph⟩ ← StoredSections.demand (Licensed src ws (fields v o)) "DYNAMIC election fields change"
  let some d := (v.dynamicExtents src o)[0]? | throw "missing original runtime DYNAMIC"
  let ⟨ds⟩ ← StoredSections.demand (v.dynamicExtents src o=#[d]) "expected one original runtime DYNAMIC"
  let ⟨area,ha⟩ ← marked (v.runtimeOrigin (some ls) src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨rows,hr⟩ ← marked (v.format.rows src area)
  let ⟨a,haddr⟩ ← marked (dynamicValue rows 5 "runtime string-table coordinate" "missing tag")
  let ⟨n,hlen⟩ ← marked (dynamicValue rows 10 "runtime string-table coordinate" "missing tag")
  let ⟨pool,hp⟩ ← marked (v.runtimeOrigin (some ls) src a n)
  let original := pool.bytes src
  let some j := rows.findIdx? (fun p => p.1==29) | throw "missing original RUNPATH"
  let idx := field src ws v.format area j .value
  let z ← StoredSections.rowPair src ws v.format area pool rows raw idx
  let ⟨(groups,uses),comparisons⟩ ← groupsAt src ws v ls rows idx pool (← counts rows idx)
  let p : PathNameRole := ⟨d,o,ls,rows,original,groups,z.before,uses⟩
  let q : PathNameRole := ⟨d,o,ls,planned rows idx,PoolIndex.window src ws pool,groups,z.after,uses⟩
  have ds' := (extents_eq ph).trans ds
  have orig := dynamic_eq ds ha hr
  have after := dynamic_eq ds' ((origin_same _ _ _ _ _ _).trans ha) (numeric_rows z.numeric)
  have op := pool_eq haddr hlen hp
  have np := pool_eq ((coord rows idx 5 (by decide) _ _).trans haddr)
    ((coord rows idx 10 (by decide) _ _).trans hlen) ((origin_same v src ws ls a n).trans hp)
  return ⟨(p,q),by
    simp [mappedRole,orig,ds,op,comparisons.1,z.original,bind,Except.bind,pure,Except.pure,p,original],by
    change v.mappedDynamic (emit src ws) ls o=.ok (d.pos,planned rows idx) at after
    simp [mappedRole,after,ds',np,comparisons.2,← show StoredSections.values rows idx=planned rows idx from rfl,
      z.fresh,PoolIndex.window_image,bind,Except.bind,pure,Except.pure,q],by
    simp only [p,q,StoredPreflight.roleKey,VersionSupport.objectKey,coord _ _ 6 (by decide),
      unchanged_filter _ _ 0x6ffffffe (by decide)],rfl,z.requested⟩
end StoredMapped
#print axioms StoredMapped.fromOriginal
