import Editor.Linkage
import Editor.AreaQuery
import Editor.NamedDynamic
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

/-- The selected file regions and operands before runtime relocation. -/
structure Layout where
  pool : Area
  slots : List Nat
  frame : List Area
  extra : List Ref := []
  poolVA : Nat := 0
  poolSizeWord : Nat := 0
  linkedNamesLen : Nat := pool.len
  poolPointerWord : Nat := 0

/-- A shared index must terminate inside both elected extents at this origin. -/
def Layout.dynamicPool (l : Layout) : Area := ⟨l.pool.pos,min l.pool.len l.linkedNamesLen⟩

def Layout.refs (l : Layout) : List Ref :=
  l.extra ++ l.slots.map (fun pos => ⟨.needed,l.dynamicPool,⟨pos,8⟩⟩)

abbrev Position (width size : Nat) := {pos : Nat // pos + width ≤ size}

def values (tags : List (Nat × α)) (kind : Nat) : List α :=
  tags.filterMap fun (k,v) => if k == kind then some v else none

private structure Tags (size : Nat) where
  needed : List (Position 8 size) := []
  metadata : List (Nat × Nat × Nat) := []
  paths : List (Role × Position 8 size) := []

/-- Only active tags and elected routing operands enter the dynamic frame. The
    same stopped fold also interprets the named table's complete rows. -/
private def tags (wanted : Nat → Bool) (f : Format) (size count pos : Nat) (bound : pos+16*count ≤ size) :
    Reading (Tags size) := do
  let cursor := fun n : Nat => {p : Nat // p+16*n ≤ size}
  let read : ∀ {n}, cursor (n+1) → Reading (Nat × Position 8 size) :=
    fun ⟨p,h⟩ => do return (← field f p 8,⟨p+8,by omega⟩)
  let next : ∀ {n}, cursor (n+1) → cursor n := fun ⟨p,h⟩ => ⟨p+16,by omega⟩
  let rows ← Editor.ActiveRows.scanM read next (·.1 == 0) (fun _ => throw "unterminated PT_DYNAMIC")
    count ⟨pos,bound⟩ []
  rows.foldrM (init := {}) fun (k,i) rest => do
    if k == 1 then return {rest with needed := i :: rest.needed}
    if k == 15 || k == 29 then
      return {rest with paths := ((if k == 15 then .rpath else .runpath),i) :: rest.paths}
    if k != 0 && (k == 5 || k == 10 || wanted k) then
      return {rest with metadata := (k,i.val,← field f i.val 8) :: rest.metadata}
    return rest

private def only (xs : List α) : Reading α :=
  match xs with | [x] => pure x | _ => throw "missing or ambiguous dynamic root"

private def touching (ps : List Entry) (va len : Nat) :=
  ps.filter fun p => p.kind == 1 && (Area.mk p.va p.extent).overlaps ⟨va,len⟩

private def nominal (p : Entry) (va len : Nat) : Option Area := do
  guard (p.info &&& 4 != 0 && p.file.len ≤ p.extent && p.va+p.extent ≤ 2^64 &&
    (Area.mk p.va p.file.len).covers ⟨va,len⟩)
  return ⟨p.file.pos+(va-p.va),len⟩

/-- A unique readable LOAD owns the entire interval with file backing. Even a partial
    intersection with a second nominal LOAD makes this choice ambiguous. -/
def backing (ps : List Entry) (va len : Nat) : Reading Area := do
  let p ← only (touching ps va len)
  let some a := nominal p va len | throw "unreadable or unbacked dynamic interval"
  return a

/-- The effective page owners must agree on one contiguous file interval. An
    enclosing nominal LOAD supplies a candidate origin; other overlapping
    declarations do not decide the effective origin. -/
def mapped (ps : Array Entry) (va len : Nat) (pages := pageSizes.filter (compatible ps)) : Reading Area := do
  let visible := fun (a : Area) => !pages.isEmpty &&
    pages.all (fun q => filePagesWith ps q (fun flags => flags &&& 4 != 0) a.pos va len)
  let some a := (touching ps.toList va len).findSome? (fun p => (nominal p va len).filter visible)
    | throw "runtime page mapping selects different bytes"
  return a

def spelling (f : Format) (pool : Area) (index : Nat) : Reading (Nat × ByteArray) := do
  return (pool.pos+index,← go (pool.len - index) (pool.pos + index) .empty)
where
  go : Nat → Nat → ByteArray → Reading ByteArray
    | 0, _, _ => throw "unterminated retained name"
    | n+1, p, name => do
      let b ← field f p 1
      if b == 0 then return name
      go n (p+1) (name.push b.toUInt8)

/-- A base-relative operand inside the active pool denotes its suffix through NUL. -/
def relativeReferent (f : Format) (ps : Array Entry) (pool : Area) (va : Nat) : Reading Area :=
  Editor.Dynamic.Linkage.relativeTarget pool va fun i => do
    return (← spelling f (← mapped ps pool.pos pool.len) i).2.size+1

/-- Every formerly successful mapped read returns its same area without any
    byte fetches, including at caller-supplied page worlds. -/
theorem mapped_of_backing (selected : (backing ps.toList va len).run.run src = .ok a)
    (visible : !pages.isEmpty && pages.all
      (fun q => filePagesWith ps q (fun flags => flags &&& 4 != 0) a.pos va len)) :
    (mapped ps va len pages).run = .done (.ok a) := by
  unfold backing at selected
  rcases rows : touching ps.toList va len with _ | ⟨p, _ | ⟨_,_⟩⟩ <;> rw [rows] at selected <;> try contradiction
  dsimp [only,bind,ExceptT.bind,ExceptT.pure,ExceptT.run,ExceptT.mk,pure,Query.bind,ExceptT.bindCont] at selected
  cases hit : nominal p va len <;> rw [hit] at selected <;> try contradiction
  injection selected with same
  subst a
  simp only [mapped,rows,List.findSome?_cons,hit,Option.filter_some,visible]
  rfl

abbrev Address := List Entry → Nat → Nat → Reading Area

/-- A consumer elects its address interpretation and optional routing operands. -/
structure OwnerReader where
  wanted : Nat → Bool
  sites : (size : Nat) → Format → List Entry → List (Nat × Nat) → Reading (List (Position 4 size))
  nameTables : (size : Nat) → ByteArray → Area → Area → Bool → Reading (Nat × List {a : Area // a.stop ≤ size}) :=
    fun _ _ _ pool _ => pure (pool.len,[])
  linked : (size : Nat) → ByteArray → List (Position 4 size) → Reading (List ({a : Area // a.stop ≤ size} × Position 4 size)) :=
    fun _ _ _ => pure []
  address : Address := backing

private def dependencies : OwnerReader := { wanted := fun _ => false, sites := fun _ _ _ _ => pure [] }

abbrev loaded (ps : List Entry) (va len : Nat) : Reading Area := mapped ps.toArray va len

private def bounded (kind : Role) (pool : {a : Area // a.stop ≤ size}) (word : Position width size) :
    {r : Ref // r.InBounds size} :=
  ⟨⟨kind,pool.val,⟨word.val,width⟩⟩,word.property,pool.property⟩

private def routing (extra : OwnerReader) (size : Nat) :
    Reading ({a : Area // a.stop ≤ size} × List (Position 8 size) × List {r : Ref // r.InBounds size} × Nat × Nat × Nat × Nat) := do
  let head ← fetch ⟨0,64⟩
  unless editFormat head do throw "requires ELF64 little endian"
  let (f,bases) ← liftExcept (programRows head size)
  let ps ← bases.mapM fun row => do
    let bs ← fetch ⟨row,f.stride true⟩
    liftExcept (readEntry f size true row bs)
  let d ← only (ps.filter (·.kind == 2))
  let physical ← extra.address ps d.va d.file.len
  unless physical == d.file && d.file.len ≤ d.extent && d.file.len % 16 == 0 do
    throw "PT_DYNAMIC disagrees with its LOAD"
  if bound : d.file.pos + 16*(d.file.len/16) ≤ size then
    let roots ← tags extra.wanted f size (d.file.len/16) d.file.pos bound
    let (pointerWord,va) ← only (values roots.metadata 5)
    let (sizeWord,len) ← only (values roots.metadata 10)
    let pool ← extra.address ps va len
    if inside : pool.stop ≤ size then
      let table := (⟨pool,inside⟩ : {a : Area // a.stop ≤ size})
      let owners ← extra.sites size f ps (roots.metadata.map fun (k,_,v) => (k,v))
      let (limit,other) ← extra.nameTables size head d.file pool (!owners.isEmpty)
      let names : {a : Area // a.stop ≤ size} := ⟨⟨pool.pos,min pool.len limit⟩,by
        simp only [Area.stop] at inside ⊢; omega⟩
      let paths := fun p => roots.paths.map (fun (kind,i) => bounded kind p i)
      let named := other.flatMap fun p => roots.needed.map (bounded .needed p) ++ paths p
      -- Another reader of a runtime vn_file can select a different string table.
      let shared ← if owners.isEmpty then pure [] else extra.linked size head owners
      return (table,roots.needed,paths names ++ named ++
        owners.map (bounded .owner table) ++ shared.map (fun (p,i) => bounded .linkedOwner p i),va,sizeWord,limit,pointerWord)
    else throw "truncated string pool"
  else throw "truncated PT_DYNAMIC"

private def routeAt (extra : OwnerReader) (size : Nat) (src : View) : Option Layout := do
  let q := (routing extra size).run
  let (pool,slots,owners,va,sizeWord,limit,pointerWord) ← (q.run src).toOption
  return ⟨pool.val,slots.map Subtype.val,q.spans src,owners.map Subtype.val,va,sizeWord,limit,pointerWord⟩

/-- Elect a nonempty pool and an ordered list of operand locations in an ELF64 LE
    ET_EXEC or ET_DYN file. The header and PHT must fit. Ambiguous origins, missing
    metadata or a missing terminator give none. The dependency-only reader ignores
    sections. A linked owner reader can acquire section metadata for a shared word. -/
def routeWithView (extra : OwnerReader) (src : View) := routeAt extra src.size src

abbrev routeWith (extra : OwnerReader) (src : ByteArray) := routeWithView extra src

abbrev route := routeWith dependencies

/-- Interpret an elected word in its own consumer's bounded pool. -/
@[simp, inline] abbrev indexedName (pool : Unit → ByteArray) (word : Area) (read : Nat → Nat → Option Nat) :=
  (read word.pos word.len).bind fun i => Indirect.spelling (pool ()) i

abbrev Ref.name (r : Ref) (src : ByteArray) := indexedName (fun _ => r.pool.bytes src) r.word (Word.readAt src)

def viewByte (v : View) (i : Nat) := (v.read i (i+1))[0]?.getD 0

@[simp] theorem viewByte_source (src : ByteArray) (i : Nat) : viewByte src i = src[i]?.getD 0 := by
  by_cases inside : i < src.size
  · have h : 0 < (src.extract i (i+1)).size := by simp [ByteArray.size_extract]; omega
    change (src.extract i (i+1))[0]?.getD 0 = _
    rw [getElem?_pos (src.extract i (i+1)) 0 h]
    simp [inside,ByteArray.getElem_extract]
  · have h : (src.extract i (i+1)).size = 0 := by simp [ByteArray.size_extract]; omega
    simp [viewByte,h,inside]

def viewWord (v : View) (pos n : Nat) : Option Nat :=
  if pos+n ≤ v.size then some (Word.valueAt (viewByte v) pos n) else none

abbrev Ref.nameView (r : Ref) (v : View) := indexedName (fun _ => v.area r.pool) r.word (viewWord v)

@[simp] theorem Ref.nameView_source (r : Ref) (src : ByteArray) :
    r.nameView (View.source src) = r.name src := by
  apply congrArg (indexedName (fun _ => r.pool.bytes src) r.word); funext pos n
  unfold viewWord Word.readAt; rw [funext (viewByte_source src)]; rfl

def indices (src : ByteArray) (l : Layout) := l.slots.mapM (Word.read src)

def namesAt (src : ByteArray) (l : Layout) :=
  let pool := l.pool.bytes src
  l.slots.mapM fun pos => indexedName (fun _ => pool) ⟨pos,8⟩ (Word.readAt src)

def names (src : ByteArray) := (route src).bind (namesAt src)

private theorem spans_congr (q : Query α) (src out : ByteArray)
    (keep : ∀ a ∈ q.spans src, a.bytes out = a.bytes src) : q.spans out = q.spans src := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    simp only [Query.spans,View.area_source,keep a (by simp [Query.spans])]
    exact congrArg (a :: ·) (ih _ fun b mem => keep b (List.mem_cons_of_mem _ mem))

/-- Agreement on the original reads suffices even when non-routing data changes. -/
theorem routeWith_stable {extra : OwnerReader} {src out : ByteArray} {l : Layout} (hs : routeWith extra src = some l)
    (size : out.size = src.size) (keep : ∀ a ∈ l.frame, a.bytes out = a.bytes src) :
    routeWith extra out = some l := by
  let q := (routing extra src.size).run
  obtain ⟨⟨p,slots,owners,va,sizeWord,limit,pointerWord⟩,_,hl⟩ := Option.bind_eq_some_iff.mp hs
  change some _ = some l at hl
  cases Option.some.inj hl
  change ∀ a ∈ q.spans src, _ at keep
  change routeAt extra out.size out = some _
  rw [size]
  simp only [routeAt]
  rw [q.locality src out keep,spans_congr q src out keep]
  exact hs

theorem route_stable {src out : ByteArray} {l : Layout} (hs : route src = some l)
    (size : out.size = src.size) (keep : ∀ a ∈ l.frame, a.bytes out = a.bytes src) :
    route out = some l := routeWith_stable hs size keep

theorem routeWith_bounds {extra : OwnerReader} {src : ByteArray} {l : Layout} (h : routeWith extra src = some l) :
    l.pool.stop ≤ src.size ∧ (∀ p ∈ l.slots, p+8 ≤ src.size) ∧ (∀ r ∈ l.refs, r.InBounds src.size) := by
  obtain ⟨⟨pool,ss,os,va,sizeWord,limit,pointerWord⟩,_,hl⟩ := Option.bind_eq_some_iff.mp h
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
    refine ⟨hb _ hp,?_⟩
    exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) pool.property

theorem slots_in_bounds {src : ByteArray} {l : Layout} (h : route src = some l) :
    ∀ pos ∈ l.slots, pos+8 ≤ src.size := (routeWith_bounds h).2.1

end ElfTheory.NeededRead
