import IndexWindows
open Patchelf Elf ClassView MappedPathSet StoredNeeded
namespace RoleAppend

deriving instance DecidableEq for Span

private def require (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

private instance {sites text site i goals} : Decidable (PathIndex.Candidate sites text site i goals) := by
  unfold PathIndex.Candidate; infer_instance

/-- Under exactly the ordinary append solver's resources, preserve its original projected object
reads as well as decoding each distinct ordinal's requested name in its framed pool. -/
structure Assignment (src text : ByteArray) (p : Plan) (goals : Array ByteArray)
    (sources : PathNameSource) (framedReads : List Span) where
  first : PathIndex
  head : p.sites[0]? = some first
  code : Nat
  words : Words
  origins : objectProtectionAt src sources (pure (words.map Prod.fst)) = .ok framedReads
  realization : assignPathIndices p.format src text p.sites first.field first.old (fun _ => true)
    p.fixed p.reads goals = .ok (some (emit src words,code))
  bounded : ∀ site ∈ p.sites.toList, code < 256^site.field.len
  assigns : ∀ site ∈ p.sites.toList,
    site.field.bytes (emit src words) = encode p.format site.field.len code
  keepsPool : ∀ area ∈ p.reads, area.bytes (emit src words) = area.bytes src
  retains : ∀ area ∈ framedReads, area.bytes (emit src words) = area.bytes src
  names : ∀ (k : Nat) (site : PathIndex) (goal : ByteArray) (area : Span), p.sites[k]? = some site → goals[k]? = some goal →
    site.counted = none → area ∈ p.reads → area.bytes src = site.pool.bytes →
    (StringTable.mk (area.bytes (emit src words))).lookup code = some goal

private theorem common {sites : Array PathIndex} {text : ByteArray} {goals : Array ByteArray}
    (rights : Licensed src (PathIndex.words f (sites.toList.map (fun r => (r,i))) ++ fixed) frame)
    (codes : ∀ r ∈ sites.toList, PathIndex.Candidate sites text r i goals) :
    PathIndex.Resources f src text sites (fun _ => true) (sites.toList.map (fun r => (r,i))) fixed frame goals := by
  refine ⟨⟨by simp [List.map_map,Function.comp_def],?_⟩,rights⟩
  intro site j member
  obtain ⟨r,hm,h⟩ := List.mem_map.mp member
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨codes _ hm,fun _ => rfl⟩

/-- Check a first common index in original role pools. No target reader runs here. -/
def qualify (src text : ByteArray) (p : Plan) (goals : Array ByteArray)
    (s : PathNameSource) :
    Except String ((framedReads : List Span) × Assignment src text p goals s framedReads) := do
  let some ⟨first,hp⟩ := p.sites[0]?.attach | throw "missing first path field"
  let some i := PathIndex.choose p.sites text first goals | throw "no shared stored index"
  let picked := p.sites.toList.map fun r => (r,i)
  let ⟨hg⟩ ← require (∀ r ∈ p.sites.toList, r.field = first.field ∧ i < 256^r.field.len ∧ PathIndex.Candidate p.sites text r i goals)
    "different physical field or selected index"
  let ws := PathIndex.words p.format picked ++ p.fixed
  let ⟨hw⟩ ← require (Licensed src ws p.reads) "conflicting original reads or assignments"
  let ⟨here,origins⟩ ← marked (objectProtectionAt src s (pure (ws.map Prod.fst)))
  let ⟨hr⟩ ← require (Licensed src ws here) "changed retained object byte"
  have resources := common hw (fun r mem => (hg r mem).2.2)
  have firstIn : first ∈ p.sites.toList := by simpa using (Array.mem_of_getElem? hp)
  have owner : (first,i) ∈ picked := List.mem_map.mpr ⟨first,firstIn,rfl⟩
  let ⟨chosen⟩ ← require (PathIndex.linkedIndex first.field first.old picked = i) "inconsistent linked index"
  have emits : assignPathIndices p.format src text p.sites first.field first.old (fun _ => true) p.fixed p.reads goals =
      .ok (some (emit src ws,PathIndex.linkedIndex first.field first.old picked)) := assignPathIndices_useful resources
  return ⟨here,first,hp,i,ws,origins,by simpa only [chosen] using emits,fun site mem => (hg site mem).2.1,fun site mem =>
      assignPathIndices_word resources (List.mem_map.mpr ⟨site,mem,rfl⟩),fun _ h => emit_read hw h,fun _ h => emit_read hr h,by
      intro k site goal area hs hn plain frame pool
      have mem : site ∈ p.sites.toList := by simpa using (Array.mem_of_getElem? hs)
      exact (originalAndFramed resources owner hs hn (hg site mem).1 plain frame pool).2⟩
end RoleAppend
