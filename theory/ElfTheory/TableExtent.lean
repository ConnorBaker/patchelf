import Editor.Window
import ElfTheory.NeededRead

namespace ElfTheory.TableExtent
open Editor.Header

/-- File offsets of the elected DT_STRSZ and sh_size, for ELF64 little endian. -/
structure Bounds where
  runtime : Nat
  linked : Nat

private def Bounds.writes (b : Bounds) (src : ByteArray) (n : Nat) : Writes :=
  if b.runtime+8 ≤ src.size ∧ b.linked+8 ≤ src.size then
    [(b.runtime,le n 8),(b.linked,le n 8)] else []

/-- Interpret a proposed common bound through the original bytes. -/
def Bounds.view (b : Bounds) (src : ByteArray) (n : Nat) := View.schedule src (b.writes src n)

def Bounds.materialize (b : Bounds) (src : ByteArray) (n : Nat) := emit src (b.writes src n)

/-- Includes queries overlapping either end of a size field. -/
theorem Bounds.view_eq (b : Bounds) (src : ByteArray) (n : Nat) :
    b.view src n = View.source (b.materialize src n) := View.schedule_eq ..

private theorem put (src : ByteArray) (p n : Nat) (room : p+8 ≤ src.size) :
    let raw := le n 8
    let out := raw.copySlice 0 src p raw.size
    out.size = src.size ∧ ∀ a : Area, (a.stop ≤ p ∨ p+8 ≤ a.pos) → a.bytes out = a.bytes src := by
  have w : (le n 8).size = 8 := by simp [le,ByteArray.size]
  obtain ⟨pre,old,post,start,width,source,written⟩ := splitWrite src (le n 8) p (by simpa only [w] using room)
  dsimp only
  rw [← written,← source]
  exact ⟨by simp [width],fun a apart => a.bytes_replace _ _ _ _ width.symm (by simpa only [start,width,w] using apart)⟩

private theorem Bounds.frame (b : Bounds) (src : ByteArray) (n : Nat) :
    let out := b.materialize src n
    out.size = src.size ∧ ∀ a : Area, (a.stop ≤ b.runtime ∨ b.runtime+8 ≤ a.pos) →
      (a.stop ≤ b.linked ∨ b.linked+8 ≤ a.pos) → a.bytes out = a.bytes src := by
  unfold materialize writes
  split
  · rename_i h
    obtain ⟨size,first⟩ := put src b.runtime n h.1
    obtain ⟨final,second⟩ := put _ b.linked n (size ▸ h.2)
    exact ⟨final.trans size,fun a d s => (second a s).trans (first a d)⟩
  · exact ⟨rfl,fun _ _ _ => rfl⟩

@[simp] theorem Bounds.size_materialize (b : Bounds) (src : ByteArray) (n : Nat) :
    (b.materialize src n).size = src.size := (b.frame src n).1

theorem Bounds.area_eq_of_disjoint (b : Bounds) (src : ByteArray) (n : Nat) (a : Area)
    (d : a.stop ≤ b.runtime ∨ b.runtime+8 ≤ a.pos) (s : a.stop ≤ b.linked ∨ b.linked+8 ≤ a.pos) :
    (b.view src n).area a = a.bytes src := by
  rw [view_eq,View.area_source]
  exact (b.frame src n).2 a d s

/-- Elect the two declarations and an unused suffix inside their original readable
    LOAD. The active directory, section contents, mapped page observations and every
    nonzero byte in the suffix constrain this source resource. -/
private def room? (src : ByteArray) (l : NeededRead.Layout) (n : Nat) : Option Bounds := do
  let ((ph,ps),(sh,ss)) ← (directory src).toOption
  let [dynamic] := ps.toList.filter (·.kind == 2) | none
  let [declared] := ss.toList.filter (·.kind == 6) | none
  let pool ← ss[declared.info]?
  guard (declared.file == dynamic.file && declared.va == dynamic.va &&
    pool.kind == 3 && pool.file == l.pool && pool.va == l.poolVA)
  let [load] := ps.toList.filter fun p =>
    p.kind == 1 && p.file.covers ⟨l.pool.pos,n⟩ && p.va+(l.pool.pos-p.file.pos) == pool.va | none
  let f := format src
  let header : Area := ⟨0,f.headerSize⟩
  let d : Area := ⟨l.poolSizeWord,8⟩
  let s : Area := ⟨pool.base+f.rowSize false,8⟩
  guard (n < 2^64 && dynamic.file.covers d && sh.covers s && !s.overlaps d &&
    !header.overlaps s && !ph.overlaps s &&
    [header,ph,sh].all (!·.overlaps d))
  discard <| readableTail? src ps ss [header,ph,sh] pool load n true (withinLoad := true)
  return ⟨d.pos,s.pos⟩

/-- The two size declarations must also lie outside the entire retained and added payload. -/
def acquire? (src : ByteArray) (l : NeededRead.Layout) (n : Nat) : Option Bounds :=
  let stop := l.pool.pos + max l.pool.len n
  (room? src l n).filter fun b => decide
    ((stop ≤ b.runtime ∨ b.runtime+8 ≤ l.pool.pos) ∧ (stop ≤ b.linked ∨ b.linked+8 ≤ l.pool.pos))

theorem acquire_pool (h : acquire? src l n = some b) :
    (b.view src n).area l.pool = l.pool.bytes src := by
  have hs := of_decide_eq_true (Option.filter_eq_some_iff.mp h).2
  exact b.area_eq_of_disjoint _ _ _ (by unfold Area.stop; omega) (by unfold Area.stop; omega)

end ElfTheory.TableExtent
