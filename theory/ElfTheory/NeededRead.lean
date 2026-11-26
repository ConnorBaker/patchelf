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

private abbrev Operand (size : Nat) := {pos : Nat // pos + 8 ≤ size}

private structure Tags (size : Nat) where
  needed : List (Operand size) := []
  strtab : List Nat := []
  strsz : List Nat := []

/-- Only active tags and the two routing operands enter the dynamic frame. -/
private def tags (f : Format) (size : Nat) :
    (count pos : Nat) → pos + 16 * count ≤ size → Reading (Tags size)
  | 0, _, _ => throw "unterminated PT_DYNAMIC"
  | n+1, pos, h => do
    let k ← field f pos 8
    if k == 0 then return {}
    let rest ← tags f size n (pos+16) (by omega)
    match k with
    | 1 => return {rest with needed := ⟨pos+8,by omega⟩ :: rest.needed}
    | 5 => return {rest with strtab := (← field f (pos+8) 8) :: rest.strtab}
    | 10 => return {rest with strsz := (← field f (pos+8) 8) :: rest.strsz}
    | _ => return rest

private def only (xs : List α) : Reading α :=
  match xs with | [x] => pure x | _ => throw "missing or ambiguous dynamic root"

/-- A unique readable LOAD owns the entire interval with file backing. Even a partial
    intersection with a second nominal LOAD makes this choice ambiguous. -/
private def backing (ps : List Entry) (va len : Nat) : Reading Area := do
  let a : Area := ⟨va,len⟩
  let owner ← only (ps.filter fun p => p.kind == 1 && (Area.mk p.va p.extent).overlaps a)
  unless owner.info &&& 4 != 0 && owner.file.len ≤ owner.extent && owner.va + owner.extent ≤ 2^64 &&
      (Area.mk owner.va owner.file.len).covers a do
    throw "unreadable or unbacked dynamic interval"
  return ⟨owner.file.pos+(va-owner.va),len⟩

private def routing (size : Nat) : Reading (Area × List (Operand size)) := do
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
    let roots ← tags f size (d.file.len/16) d.file.pos bound
    let pool ← backing ps (← only roots.strtab) (← only roots.strsz)
    return (pool,roots.needed)
  else throw "truncated PT_DYNAMIC"

private def routeAt (size : Nat) (src : ByteArray) : Option Layout := do
  let q := (routing size).run
  let (pool,slots) ← (q.run src).toOption
  return ⟨pool,slots.map Subtype.val,q.spans src⟩

/-- Elect a nonempty pool and an ordered list of operand locations in an ELF64 LE
    ET_EXEC or ET_DYN file. The header and PHT must fit. Ambiguous origins, missing
    metadata or a missing terminator give none. Section tables play no role. -/
def route (src : ByteArray) := routeAt src.size src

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
theorem route_stable {src out : ByteArray} {l : Layout} (hs : route src = some l)
    (size : out.size = src.size) (keep : ∀ a ∈ l.frame, a.bytes out = a.bytes src) :
    route out = some l := by
  let q := (routing src.size).run
  obtain ⟨⟨p,slots⟩,hq,hl⟩ := Option.bind_eq_some_iff.mp hs
  change some _ = some l at hl
  cases Option.some.inj hl
  change ∀ a ∈ q.spans src, _ at keep
  rw [route,size]
  simp only [routeAt]
  rw [q.locality src out keep,spans_congr q src out keep]
  exact hs

theorem slots_in_bounds {src : ByteArray} {l : Layout} (h : route src = some l) :
    ∀ pos ∈ l.slots, pos+8 ≤ src.size := by
  obtain ⟨⟨_,slots⟩,_,hl⟩ := Option.bind_eq_some_iff.mp h
  change some _ = some l at hl
  cases Option.some.inj hl
  intro p hp
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  exact s.property

end ElfTheory.NeededRead
