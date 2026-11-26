import Editor.AreaQuery
import ElfTheory.Indirect
import ElfTheory.Word

namespace ElfTheory.NeededRead
open Editor.Header Acquisition

/-- The nominal file-backed program-header view, before runtime relocation. -/
structure Layout where
  pool : Area
  slots : List Nat
  frame : List Area
  owners : List Nat := []

abbrev Position (width size : Nat) := {pos : Nat // pos + width ≤ size}

/-- Extra tag values enter the original read frame only when this consumer elects them. -/
structure OwnerReader where
  wanted : Nat → Bool
  sites : (size : Nat) → Format → List Entry → List (Nat × Nat) → Reading (List (Position 4 size))

private def dependencies : OwnerReader := ⟨fun _ => false,fun _ _ _ _ => pure []⟩

def values (tags : List (Nat × Nat)) (kind : Nat) : List Nat :=
  tags.filterMap fun (k,v) => if k == kind then some v else none

private structure Tags (size : Nat) where
  needed : List (Position 8 size) := []
  metadata : List (Nat × Nat) := []

/-- Only active tags and elected routing operands enter the dynamic frame. -/
private def tags (wanted : Nat → Bool) (f : Format) (size : Nat) :
    (count pos : Nat) → pos + 16 * count ≤ size → Reading (Tags size)
  | 0, _, _ => throw "unterminated PT_DYNAMIC"
  | n+1, pos, h => do
    let k ← field f pos 8
    if k == 0 then return {}
    let rest ← tags wanted f size n (pos+16) (by omega)
    if k == 1 then return {rest with needed := ⟨pos+8,by omega⟩ :: rest.needed}
    if k == 5 || k == 10 || wanted k then
      return {rest with metadata := (k,← field f (pos+8) 8) :: rest.metadata}
    return rest

private def only (xs : List α) : Reading α :=
  match xs with | [x] => pure x | _ => throw "missing or ambiguous dynamic root"

/-- A unique readable LOAD owns the entire interval with file backing. Even a partial
    intersection with a second nominal LOAD makes this choice ambiguous. -/
def backing (ps : List Entry) (va len : Nat) : Reading Area := do
  let a : Area := ⟨va,len⟩
  let owner ← only (ps.filter fun p => p.kind == 1 && (Area.mk p.va p.extent).overlaps a)
  unless owner.info &&& 4 != 0 && owner.file.len ≤ owner.extent && owner.va + owner.extent ≤ 2^64 &&
      (Area.mk owner.va owner.file.len).covers a do
    throw "unreadable or unbacked dynamic interval"
  return ⟨owner.file.pos+(va-owner.va),len⟩

private def routing (extra : OwnerReader) (size : Nat) :
    Reading ({a : Area // a.stop ≤ size} × List (Position 8 size) × List (Position 4 size)) := do
  let head ← fetch ⟨0,64⟩
  unless editFormat head do throw "requires ELF64 little endian"
  let (f,bases) ← liftExcept (programRows head size)
  let ps ← bases.mapM fun row => do
    let bs ← fetch ⟨row,f.stride true⟩
    liftExcept (readEntry f size true row bs)
  let d ← only (ps.filter (·.kind == 2))
  let physical ← backing ps d.va d.file.len
  unless physical == d.file && d.file.len ≤ d.extent && d.file.len % 16 == 0 do
    throw "PT_DYNAMIC disagrees with its LOAD"
  if bound : d.file.pos + 16*(d.file.len/16) ≤ size then
    let roots ← tags extra.wanted f size (d.file.len/16) d.file.pos bound
    let pool ← backing ps (← only (values roots.metadata 5)) (← only (values roots.metadata 10))
    if inside : pool.stop ≤ size then
      return (⟨pool,inside⟩,roots.needed,← extra.sites size f ps roots.metadata)
    else throw "truncated string pool"
  else throw "truncated PT_DYNAMIC"

private def routeAt (extra : OwnerReader) (size : Nat) (src : ByteArray) : Option Layout := do
  let q := (routing extra size).run
  let (pool,slots,owners) ← (q.run src).toOption
  return ⟨pool.val,slots.map Subtype.val,q.spans src,owners.map Subtype.val⟩

/-- Elect a nonempty pool and an ordered list of operand locations in an ELF64 LE
    ET_EXEC or ET_DYN file. The header and PHT must fit. Ambiguous origins, missing
    metadata or a missing terminator give none. Section tables play no role. -/
def routeWith (extra : OwnerReader) (src : ByteArray) := routeAt extra src.size src

abbrev route := routeWith dependencies

def indices (src : ByteArray) (l : Layout) := l.slots.mapM (Word.read src)

def namesAt (src : ByteArray) (l : Layout) :=
  let spell := Indirect.spelling (l.pool.bytes src)
  l.slots.mapM fun pos => (Word.read src pos).bind spell

def names (src : ByteArray) := (route src).bind (namesAt src)

private theorem spans_congr (q : Query α) (src out : ByteArray)
    (keep : ∀ a ∈ q.spans src, a.bytes out = a.bytes src) : q.spans out = q.spans src := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    simp only [Query.spans,keep a (by simp [Query.spans])]
    exact congrArg (a :: ·) (ih _ fun b mem => keep b (List.mem_cons_of_mem _ mem))

/-- Agreement on the original reads suffices even when non-routing data changes. -/
theorem routeWith_stable {extra : OwnerReader} {src out : ByteArray} {l : Layout} (hs : routeWith extra src = some l)
    (size : out.size = src.size) (keep : ∀ a ∈ l.frame, a.bytes out = a.bytes src) :
    routeWith extra out = some l := by
  let q := (routing extra src.size).run
  obtain ⟨⟨p,slots,owners⟩,_,hl⟩ := Option.bind_eq_some_iff.mp hs
  change some _ = some l at hl
  cases Option.some.inj hl
  change ∀ a ∈ q.spans src, _ at keep
  rw [routeWith,size]
  simp only [routeAt]
  rw [q.locality src out keep,spans_congr q src out keep]
  exact hs

theorem route_stable {src out : ByteArray} {l : Layout} (hs : route src = some l)
    (size : out.size = src.size) (keep : ∀ a ∈ l.frame, a.bytes out = a.bytes src) :
    route out = some l := routeWith_stable hs size keep

private theorem positions (xs : List (Position w n)) : ∀ p ∈ xs.map Subtype.val, p+w ≤ n := by
  intro p hp
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  exact s.property

theorem routeWith_bounds {extra : OwnerReader} {src : ByteArray} {l : Layout} (h : routeWith extra src = some l) :
    l.pool.stop ≤ src.size ∧ (∀ p ∈ l.slots, p+8 ≤ src.size) ∧ (∀ p ∈ l.owners, p+4 ≤ src.size) := by
  obtain ⟨⟨pool,ss,os⟩,_,hl⟩ := Option.bind_eq_some_iff.mp h
  change some _ = some l at hl
  cases Option.some.inj hl
  exact ⟨pool.property,positions ss,positions os⟩

theorem slots_in_bounds {src : ByteArray} {l : Layout} (h : route src = some l) :
    ∀ pos ∈ l.slots, pos+8 ≤ src.size := (routeWith_bounds h).2.1

end ElfTheory.NeededRead
