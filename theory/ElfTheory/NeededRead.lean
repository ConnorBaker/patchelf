import Editor.AreaQuery
import ElfTheory.Indirect
import ElfTheory.Word

namespace ElfTheory.NeededRead
open Editor.Header Acquisition

inductive Role where
  | needed | owner | linkedOwner | runpath | rpath
  deriving DecidableEq, Repr

/-- A consumer of an index word interprets it in its own bounded string table. -/
structure Ref where
  role : Role
  pool : Area
  word : Area

def Ref.InBounds (r : Ref) (size : Nat) := r.word.stop ≤ size ∧ r.pool.stop ≤ size

/-- The nominal file-backed program-header view, before runtime relocation. -/
structure Layout where
  pool : Area
  slots : List Nat
  frame : List Area
  extra : List Ref := []

def Layout.refs (l : Layout) : List Ref :=
  l.extra ++ l.slots.map (fun pos => ⟨.needed,l.pool,⟨pos,8⟩⟩)

abbrev Position (width size : Nat) := {pos : Nat // pos + width ≤ size}

/-- Extra tag values enter the original read frame only when this consumer elects them. -/
structure OwnerReader where
  wanted : Nat → Bool
  sites : (size : Nat) → Format → List Entry → List (Nat × Nat) → Reading (List (Position 4 size))
  linked : (size : Nat) → ByteArray → List (Position 4 size) → Reading (List ({a : Area // a.stop ≤ size} × Position 4 size)) :=
    fun _ _ _ => pure []

private def dependencies : OwnerReader := { wanted := fun _ => false, sites := fun _ _ _ _ => pure [] }

def values (tags : List (Nat × Nat)) (kind : Nat) : List Nat :=
  tags.filterMap fun (k,v) => if k == kind then some v else none

private structure Tags (size : Nat) where
  needed : List (Position 8 size) := []
  metadata : List (Nat × Nat) := []
  paths : List (Role × Position 8 size) := []

/-- Only active tags and elected routing operands enter the dynamic frame. -/
private def tags (wanted : Nat → Bool) (f : Format) (size : Nat) :
    (count pos : Nat) → pos + 16 * count ≤ size → Reading (Tags size)
  | 0, _, _ => throw "unterminated PT_DYNAMIC"
  | n+1, pos, h => do
    let k ← field f pos 8
    if k == 0 then return {}
    let rest ← tags wanted f size n (pos+16) (by omega)
    if k == 1 then return {rest with needed := ⟨pos+8,by omega⟩ :: rest.needed}
    if k == 15 || k == 29 then
      return {rest with paths := ((if k == 15 then .rpath else .runpath),⟨pos+8,by omega⟩) :: rest.paths}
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

private def bounded (kind : Role) (pool : {a : Area // a.stop ≤ size}) (word : Position width size) :
    {r : Ref // r.InBounds size} :=
  ⟨⟨kind,pool.val,⟨word.val,width⟩⟩,word.property,pool.property⟩

private def routing (extra : OwnerReader) (size : Nat) :
    Reading ({a : Area // a.stop ≤ size} × List (Position 8 size) × List {r : Ref // r.InBounds size}) := do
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
      let table := (⟨pool,inside⟩ : {a : Area // a.stop ≤ size})
      let owners ← extra.sites size f ps roots.metadata
      -- Another reader of a runtime vn_file can select a different string table.
      let shared ← if owners.isEmpty then pure [] else extra.linked size head owners
      return (table,roots.needed,roots.paths.map (fun (kind,i) => bounded kind table i) ++
        owners.map (bounded .owner table) ++ shared.map (fun (p,i) => bounded .linkedOwner p i))
    else throw "truncated string pool"
  else throw "truncated PT_DYNAMIC"

private def routeAt (extra : OwnerReader) (size : Nat) (src : ByteArray) : Option Layout := do
  let q := (routing extra size).run
  let (pool,slots,owners) ← (q.run src).toOption
  return ⟨pool.val,slots.map Subtype.val,q.spans src,owners.map Subtype.val⟩

/-- Elect a nonempty pool and an ordered list of operand locations in an ELF64 LE
    ET_EXEC or ET_DYN file. The header and PHT must fit. Ambiguous origins, missing
    metadata or a missing terminator give none. The dependency-only reader ignores
    sections. A linked owner reader can acquire section metadata for a shared word. -/
def routeWith (extra : OwnerReader) (src : ByteArray) := routeAt extra src.size src

abbrev route := routeWith dependencies

def Ref.name (r : Ref) (src : ByteArray) :=
  (Word.readAt src r.word.pos r.word.len).bind (Indirect.spelling (r.pool.bytes src))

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

theorem routeWith_bounds {extra : OwnerReader} {src : ByteArray} {l : Layout} (h : routeWith extra src = some l) :
    l.pool.stop ≤ src.size ∧ (∀ p ∈ l.slots, p+8 ≤ src.size) ∧ (∀ r ∈ l.refs, r.InBounds src.size) := by
  obtain ⟨⟨pool,ss,os⟩,_,hl⟩ := Option.bind_eq_some_iff.mp h
  change some _ = some l at hl
  cases Option.some.inj hl
  have hb : ∀ p ∈ ss.map Subtype.val, p+8 ≤ src.size := by
    intro p mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact i.property
  refine ⟨pool.property,hb,?_⟩
  intro r mem
  rcases List.mem_append.mp mem with other | needed
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp other
    exact i.property
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp needed
    exact ⟨hb _ hp,pool.property⟩

theorem slots_in_bounds {src : ByteArray} {l : Layout} (h : route src = some l) :
    ∀ pos ∈ l.slots, pos+8 ≤ src.size := (routeWith_bounds h).2.1

end ElfTheory.NeededRead
