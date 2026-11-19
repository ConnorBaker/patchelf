import StagedView
namespace Patchelf.Research.SourceStage
open Elf ClassView ProductionInsertion

abbrev originalProg (src : ByteArray) (i : Nat) := le64.field src le64.program (pbase src i)
abbrev originalSec (src : ByteArray) (i : Nat) := le64.field src le64.sectionTable (sbase src i)

theorem source_metadata (v : View) (src : ByteArray) (p : PathPlacement) (g : Geometry v src p)
    (seen : view src = .ok v)
    (bounds : ∀ i < sourceHeader src .shnum, let s := originalSec src i
      s .kind = 8 ∨ s .offset + s .fileSize ≤ src.size) :
    v = metadata (sourceHeader src) (originalProg src) (originalSec src) :=
  Except.ok.inj (seen.symm.trans (view_of_fields _ _ _ _ g.magic g.cls g.order g.ver rfl
    g.headerFits (fun _ _ => rfl) (fun _ _ => rfl) bounds))

theorem table_shape {v src p} (old : v = metadata (sourceHeader src) (originalProg src) (originalSec src)) :
    (stagedView v src p).format = v.format ∧ (stagedView v src p).pht = v.pht ∧
    (stagedView v src p).segments.size = v.segments.size ∧ (stagedView v src p).names = v.names := by
  simp [old,metadata,tabulate]

theorem table_get (n : Nat) (f : Nat → α) (i : Nat) :
    (tabulate n f)[i]? = if i < n then some (f i) else none := by
  by_cases hi : i < n
  · simp [tabulate,hi]
  · simp [tabulate,hi]

theorem foreign_segment {v src p i} {old : Segment}
    (source : v = metadata (sourceHeader src) (originalProg src) (originalSec src))
    (read : v.segments[i]? = some old)
    (untouched : ∀ i < sourceHeader src .phnum, i ≠ p.load →
      programs v src p i = originalProg src i) (other : i ≠ p.load) :
    (stagedView v src p).segments[i]? = some old := by
  rw [source] at read
  simp only [metadata,table_get] at read ⊢
  split at read
  next hi =>
    rw [if_pos hi,untouched i hi other]
    exact read
  next => contradiction

def moveSection (p : PathPlacement) (pool s : ClassView.Section) : ClassView.Section :=
  if s == pool then {s with file := ⟨p.off,p.poolSize⟩, addr := p.addr} else s

theorem move_name (p : PathPlacement) (pool s : ClassView.Section) :
    (moveSection p pool s).name = s.name := by unfold moveSection; split <;> rfl

theorem section_table {v src p} (pool : ClassView.Section)
    (source : v = metadata (sourceHeader src) (originalProg src) (originalSec src))
    (fields : ∀ i < sourceHeader src .shnum, sectionAt (sections v src p i) =
      moveSection p pool (sectionAt (originalSec src i))) :
    (stagedView v src p).sections = v.sections.map (moveSection p pool) := by
  rw [congrArg View.sections source]
  apply Array.ext_getElem?; intro i
  simp only [metadata,Array.getElem?_map,table_get]
  split
  next hi => simp [fields i hi]
  next => rfl

theorem moved_binding {v w : View} {old stage : ByteArray} {ns s : ClassView.Section}
    (m : ClassView.Section → ClassView.Section) (table : w.sections = v.sections.map m)
    (names : w.names = v.names) (selected : v.sections[v.names]? = some ns)
    (nsFixed : m ns = ns) (stringBytes : ns.file.bytes stage = ns.file.bytes old)
    (preserves : ∀ r, (m r).name = r.name)
    (name : String) (before : v.section old name = .ok s) :
    w.section stage name = .ok (m s) := by
  unfold View.section at before ⊢
  simp only [table,names,Array.getElem?_map,selected,Option.map_some,nsFixed,stringBytes] at *
  split at before
  next yes =>
    rw [if_pos yes]
    simp only [pure_bind,Array.find?_map] at *
    have same : (fun r : ClassView.Section =>
        (StringTable.mk (ns.file.bytes old)).lookup r.name == some name.toUTF8) ∘ m =
        (fun r => (StringTable.mk (ns.file.bytes old)).lookup r.name == some name.toUTF8) := by
      funext r
      simp [preserves]
    rw [same]
    split at before
    next a found => rw [found]; cases before; rfl
    next => contradiction
  next => contradiction
end Patchelf.Research.SourceStage
