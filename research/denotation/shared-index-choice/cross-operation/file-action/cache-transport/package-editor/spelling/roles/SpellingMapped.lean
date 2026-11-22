import PhysicalOwners
import CountsForRows
import GroupPair
import Paired
import SpellingRows
open Patchelf Elf ClassView StoredNeeded StoredMeaning
namespace SpellingRoles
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

private theorem filtered {r q : Rows} {tag : Nat} (h : q.filter (·.1 == tag)=r.filter (·.1 == tag))
    (role missing : String) : dynamicValue q tag role missing = dynamicValue r tag role missing := by
  unfold dynamicValue
  rw [h]

def groupsAt (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (rs : Rows)
    (qs : Rows) (pool : Span) :
    E {g // roleGroups v v.format src ls rs (pool.bytes src)=.ok g ∧
        roleGroups v v.format (emit src ws) ls qs (pool.bytes (emit src ws))=.ok g} := do
  let ⟨both⟩ ← StoredSections.demand (rs.any (fun row => row.1==6)=true ∧
    qs.any (fun row => row.1==6)=true) "no dynamic symbols"
  let ⟨a,ha⟩ ← marked (dynamicValue rs 6 "ambiguous runtime symbols" "missing runtime symbols")
  let ⟨stride,hs⟩ ← marked (dynamicValue rs 11 "ambiguous runtime symbol stride" "missing runtime symbol stride")
  let ⟨yes⟩ ← StoredSections.demand (stride=v.format.symbol.size) "original symbol stride differs"
  let ⟨fc⟩ ← insist (qs.filter (·.1 == 6)=rs.filter (·.1 == 6) ∧
    qs.filter (·.1 == 11)=rs.filter (·.1 == 11)) "symbol coordinate differs"
  have a' : dynamicValue qs 6 "ambiguous runtime symbols" "missing runtime symbols" = .ok a := by
    exact (filtered fc.1 _ _).trans ha
  have s' : dynamicValue qs 11 "ambiguous runtime symbol stride" "missing runtime symbol stride" = .ok stride := by
    exact (filtered fc.2 _ _).trans hs
  let ⟨c,hc⟩ ← marked (v.runtimeNameCounts64 src ls rs)
  let ⟨hc'⟩ ← RuntimePathStop.countsForRows v src ws ls rs qs
  let ⟨same⟩ ← allReads (lengths v v.format a c) (groupEqual v src ws ls a · pool)
  let ⟨groups,hg⟩ ← marked (groupLoop v v.format a c (groupRead v v.format src ls a (pool.bytes src)))
  have hnew := (groups_congr same).trans hg
  return ⟨(groups,c.uses),by
    unfold roleGroups
    simp only [both.1, ↓reduceIte,ha,hc,hs,yes,beq_self_eq_true,need,bind,Except.bind,
      ↓reduceIte,pure,Except.pure]
    split <;> simp [hg],by
    unfold roleGroups
    simp only [both.2,↓reduceIte,a',hc'.trans hc,
      s',yes,beq_self_eq_true,need,bind,Except.bind,↓reduceIte,pure,Except.pure]
    split <;> simp [hnew]⟩

def value (pairs : List Names) (r : PathNameRole) := (r.symbols,r.strings.map (nameAction pairs))
def readValue (r : PathNameRole) := (r.symbols,r.strings)

def mapped (src : ByteArray) (ws : Words) (pairs : List Names) (v : View) (ls : List LoadPages) (o : Nat) :
    E (StoredDispatch.Both (mappedRole v v.format src ls o) (mappedRole v v.format (emit src ws) ls o)
      (value pairs) readValue) := do
  let ⟨ph⟩ ← StoredSections.demand (Licensed src ws (fields v o)) "DYNAMIC election fields change"
  let some d := (v.dynamicExtents src o)[0]? | throw "missing original runtime DYNAMIC"
  let ⟨ds⟩ ← StoredSections.demand (v.dynamicExtents src o=#[d]) "expected one original runtime DYNAMIC"
  let ⟨area,ha⟩ ← marked (v.runtimeOrigin (some ls) src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨rows,hr⟩ ← marked (v.format.rows src area)
  let ⟨a,haddr⟩ ← marked (dynamicValue rows 5 "runtime string-table coordinate" "missing tag")
  let ⟨n,hlen⟩ ← marked (dynamicValue rows 10 "runtime string-table coordinate" "missing tag")
  let ⟨pool,hp⟩ ← marked (v.runtimeOrigin (some ls) src a n)

  let qs := nextRows src ws v.format area rows
  let ⟨num⟩ ← insist (Numeric src ws v.format area qs) "DYNAMIC tags or stop changed"
  let ⟨sel⟩ ← insist (qs.filter (·.1 == 5)=rows.filter (·.1 == 5) ∧
    qs.filter (·.1 == 10)=rows.filter (·.1 == 10)) "string-table coordinates changed"
  let ⟨ns,old,fresh⟩ ← strings src ws pool pairs rows qs
  let ⟨(syms,uses),gl,gr⟩ ← groupsAt src ws v ls rows qs pool
  let left : PathNameRole := ⟨d,o,ls,rows,pool.bytes src,syms,ns,uses⟩
  let right : PathNameRole := ⟨d,o,ls,qs,pool.bytes (emit src ws),syms,ns.map (nameAction pairs),uses⟩
  have ds' := (extents_eq ph).trans ds
  have l := dynamic_eq ds ha hr
  have r := dynamic_eq ds' ((origin_same _ _ _ _ _ _).trans ha) (numeric_rows num)
  have pl := pool_eq haddr hlen hp
  have pr := pool_eq (rs:=qs) ((filtered sel.1 _ _).trans haddr)
    ((filtered sel.2 _ _).trans hlen) ((origin_same v src ws ls a n).trans hp)
  return ⟨left,right,by simp [mappedRole,l,ds,pl,gl,old,bind,Except.bind,pure,Except.pure,left],
    by simp [mappedRole,r,ds',pr,gr,fresh,bind,Except.bind,pure,Except.pure,right],rfl⟩

end SpellingRoles
