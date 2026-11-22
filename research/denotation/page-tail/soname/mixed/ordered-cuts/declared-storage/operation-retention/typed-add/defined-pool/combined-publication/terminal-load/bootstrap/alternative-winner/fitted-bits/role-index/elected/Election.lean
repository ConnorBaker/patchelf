import Tables
import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf ClassView StoredNeeded
namespace IndexedNames

abbrev Worlds := List (Nat × List (List LoadPages × Nat))

def worlds (v : View) (b : ByteArray) := activeWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both

/-- The exact linked scan inside pathNameSourceFor; sh_link independently elects the pool. -/
def linked (v : View) (b : ByteArray) (s : ClassView.Section) : E PathStrings := do
  let some pool := v.sections[s.link]? | throw "missing linked string table"
  need (s.file.within b.size && pool.file.within b.size) "name source outside file"
  let rows ← v.format.rows b ⟨s.file.pos,s.file.len/v.format.dynamic.size*v.format.dynamic.size⟩
  pathRoleStrings (pool.file.bytes b) rows

def expected (raw : ByteArray) (tag : Nat) (oldPool : ByteArray) (rs : Rows) :=
  (rs.toList.filterMap (want oldPool raw tag)).toArray

structure LinkedRead (src : ByteArray) (ws : Words) (raw : ByteArray) (tag : Nat) (v : View) (s : ClassView.Section) where
  pool : ClassView.Section
  rows : Rows
  binding : v.sections[s.link]? = some pool
  original : v.format.rows src ⟨s.file.pos,s.file.len/v.format.dynamic.size*v.format.dynamic.size⟩ = .ok rows
  fresh : linked v (emit src ws) s = .ok (expected raw tag (pool.file.bytes src) rows)

def declared (src : ByteArray) (ws : Words) (raw : ByteArray) (tag : Nat) (v : View) (s : ClassView.Section)
    (mode : tag = 15 ∨ tag = 29) : E (LinkedRead src ws raw tag v s) := do
  let ⟨some p,hp⟩ ← marked (pure (v.sections[s.link]?) : E _) | throw "missing linked table"
  have sel := Except.ok.inj hp
  let ⟨fits,room⟩ ← needP ((s.file.within src.size && p.file.within src.size) = true ∧ p.file.pos+p.file.len ≤ src.size)
    "source section or string table outside file"
  let table := Span.mk s.file.pos (s.file.len/v.format.dynamic.size*v.format.dynamic.size)
  let ⟨old,original⟩ ← marked (v.format.rows src table)
  let ⟨rows⟩ ← decoded src ws v.format table (old.map (row tag))
  let ⟨names⟩ ← role src ws p.file old raw tag room mode
  return ⟨p,old,sel,original,by
    unfold linked
    simp only [sel,emit_size,fits,need,if_true,pure,Except.pure,bind,Except.bind]
    exact (show _ from by rw [show v.format.rows (emit src ws) _ = _ from rows]; exact names)⟩

structure Election (src : ByteArray) (ws : Words) (raw : ByteArray) (tag : Nat) where
  v : View
  roster : Worlds
  originally : view src = .ok v
  freshView : view (emit src ws) = .ok v
  originalWorlds : worlds v src = .ok roster
  freshWorlds : worlds v (emit src ws) = .ok roster
  linkedAt : ∀ s ∈ v.sections, s.kind = 6 → Nonempty (LinkedRead src ws raw tag v s)
  mappedAt : ∀ w ∈ roster, ∀ r ∈ w.2, Nonempty (Read src ws raw tag v r.1 r.2)

def elected (src : ByteArray) (ws : Words) (raw : ByteArray) (tag : Nat) :
    E (Election src ws raw tag) := do
  let ⟨mode⟩ ← needP (tag = 15 ∨ tag = 29) "unsupported SET mode"
  let ⟨v,parsed⟩ ← marked (view src)
  let ⟨f,id⟩ ← marked (identify src)
  let ⟨same⟩ ← needP (f = v.format) "source format differs"
  let ⟨head⟩ ← needP (Licensed src ws (DormantFrame.footprint src v.format)) "changed structural view"
  let ⟨ph⟩ ← needP (Licensed src ws (MipsPrelude.phtReads v v.pht.pos)) "changed nominal program table"
  let ⟨roster,election⟩ ← marked (worlds v src)
  have fields := List.map_congr_left (l := List.range v.segments.size)
    (fun i hi => MipsPrelude.fields_frame ph (List.mem_range.mp hi))
  have again : worlds v (emit src ws) = .ok roster := by
    unfold MipsPrelude.fields at fields
    simpa only [worlds,activeWorlds,phtWorlds,View.phBase,fields] using election
  let checkLinked (s : ClassView.Section) : E (PLift (s.kind=6 → Nonempty (LinkedRead src ws raw tag v s))) := do
    if h : s.kind=6 then
      let out ← declared src ws raw tag v s mode
      return ⟨fun _ => ⟨out⟩⟩
    else return ⟨fun hh => (h hh).elim⟩
  let ⟨ss⟩ ← VersionSupport.allFacts checkLinked v.sections.toList
  let checkRole (r : List LoadPages × Nat) : E (PLift (Nonempty (Read src ws raw tag v r.1 r.2))) := do
    let ⟨keep⟩ ← needP (Licensed src ws (MipsPrelude.phtReads v r.2)) "changed selected program table"
    return ⟨⟨← mapped src ws raw tag v r.1 r.2 mode (MipsPrelude.extents_frame keep)⟩⟩
  let ⟨rs⟩ ← VersionSupport.allFacts (fun (w : Nat × List (List LoadPages × Nat)) =>
    VersionSupport.allFacts checkRole w.2) roster
  return ⟨v,roster,parsed,(DormantFrame.view_emit_footprint src ws _ (same ▸ id) head).trans parsed,election,
    again,fun s hs => ss s (by simpa using hs),rs⟩

end IndexedNames
#print axioms IndexedNames.elected
