import Placed
open Patchelf Elf ClassView StoredNeeded I386Image PoolReferents
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource
variable {src raw : ByteArray} {p : Plan} {f : Format}

abbrev copied (p : Plan) (raw : ByteArray) := p.base.pool ++ raw.push 0
abbrev image (p : Plan) (s : ByteArray) := emit s p.words
abbrev changes (p : Plan) (raw : ByteArray) := relocated p.address (copied p raw).size

structure First (src raw : ByteArray) (p : Plan) : Prop where
  license : Licensed src p.words p.reads
  payload : (p.area,copied p raw) ∈ p.words

theorem First.wire (h : First src raw p) : p.area.bytes (image p src) = copied p raw :=
  DynamicRows.written h.license h.payload

theorem First.copies (h : First src raw p) (old : Span) (reader : old ∈ p.reads)
    (original : old.bytes src=p.base.pool) :
    ((StringTable.mk (p.area.bytes (image p src))).lookup p.base.pool.size = some (InterpSection.visible raw)) ∧
    ∀ i v, (StringTable.mk (old.bytes src)).lookup i=some v →
      (StringTable.mk (old.bytes (image p src))).lookup i=some v ∧
      (StringTable.mk (p.area.bytes (image p src))).lookup i=some v := by
  rw [h.wire,DynamicRows.preserved h.license reader,original]
  exact ⟨StringTable.lookup_of_stored_bytes _ _ _ (PoolAppend.countedTail _ _),
    fun i v seen => ⟨seen,Research.ProductionInsertion.retained_pool_read _ _ i v seen⟩⟩

theorem first_reached {source : PathNameSource} {force : Bool}
    (selected : select src source raw force = .ok p) (h : First src raw p) :
    moveRawPool src source raw force = finish src raw force p ∧
    DynamicRows.write src p.words p.reads = .ok (image p src) ∧
    p.area.bytes (image p src) = copied p raw :=
  ⟨by rw [←actual,reach,selected]; rfl, DynamicRows.write_useful h.license,h.wire⟩

def readable (b : ByteArray) (rows : Array (Nat × Nat)) : Bool :=
  rows.all fun r => !pathStringTag r.1 || ((StringTable.mk b).lookup r.2).isSome

theorem First.names (h : First src raw p) (yes : readable p.base.pool rows) :
    pathRoleStrings (p.area.bytes (image p src)) (rows.map (changes p raw)) =
      pathRoleStrings p.base.pool rows := by
  rw [h.wire]
  apply PoolReferents.role
  intro r hr ht
  simpa [ht] using Array.all_eq_true'.mp yes r hr

theorem First.symbols (h : First src raw p) (kept : Licensed src p.words [syms])
    (seen : StoredRunpath.names f (syms.bytes src) p.base.pool = .ok ns) :
    StoredRunpath.names f (syms.bytes (image p src)) (p.area.bytes (image p src)) = .ok ns := by
  rw [h.wire,emit_read kept (List.mem_singleton_self _)]
  exact ImportPlacement.names_append _ _ _ _ _ seen

def linkedRead (out : ByteArray) (ord : Nat) : Except String PathStrings := do
    let v ← view out
    let s ← v.sections[ord]?.elim (.error "missing DYNAMIC") .ok
    let c ← v.sections[s.link]?.elim (.error "missing linked STRTAB") .ok
    pathRoleStrings (c.file.bytes out) (← v.format.rows out ⟨s.file.pos,s.file.len/v.format.dynamic.size*v.format.dynamic.size⟩)

def linked (p : Plan) (src raw : ByteArray) (f : Format) (h : First src raw p)
    (g : (p.model src f).Frame) (ord : Nat) (old : PathNameRole) := do
  let m := p.model src f
  let ⟨sec,atSec⟩ ← getRead (m.v.sections[ord]?.elim (.error "missing DYNAMIC") .ok)
  let ⟨pool,atPool⟩ ← getRead (m.v.sections[sec.link]?.elim (.error "missing linked STRTAB") .ok)
  let ⟨shape⟩ ← demand (sec.kind=6 ∧ pool.kind=3 ∧ pool.file=p.area ∧
    old.pool=p.base.pool ∧ readable p.base.pool old.rows = true) "linked original roles"
  let span : Span := ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
  let ⟨rows⟩ ← decoded m g span (old.rows.map (changes p raw))
  return (⟨by
    change (do let v ← view m.out; let s ← _; let c ← _; _) = _
    rw [m.parsed g]; dsimp only [Except.bind,bind]
    rw [atSec]; dsimp only [Except.bind,bind]
    rw [atPool]; dsimp only [Except.bind,bind]
    rw [show m.v.format.rows m.out ⟨sec.file.pos,sec.file.len/m.v.format.dynamic.size*m.v.format.dynamic.size⟩ = _ from rows]; dsimp only [Except.bind,bind]
    rw [shape.2.2.1,model_out,shape.2.2.2.1]
    exact h.names shape.2.2.2.2⟩ : PLift (linkedRead m.out ord=pathRoleStrings old.pool old.rows))
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
