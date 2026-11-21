import MovedCleanup
open Patchelf Elf ClassView MappedPathSet PoolSource PoolIndex StoredNeeded I386Image
namespace Moved

/-- Separately select a unique linked DYNAMIC and follow its declared pool link. -/
def linkedPool (s : PathNameSource) : E (PathNameRole × Span) := do
  let #[r] := s.linked | throw "expected one linked DYNAMIC role"
  let #[d] := s.view.sections.filter (fun x => x.kind==6 && x.file==r.extent)
    | throw "expected one matching section"
  let some pool := s.view.sections[d.link]? | throw "bad section link"
  return (r,pool.file)

structure Sites where
  name : ByteArray
  original : Nat
  copy : Nat
  deriving DecidableEq, Repr

/-- This observer does not inspect the cleanup occurrence list or write schedule. -/
def sites (before after : PathNameSource) : E Sites := do
  let (old,pool) ← linkedPool before
  let (next,relocated) ← linkedPool after
  let #[(_,idx)] := old.rows.filter (fun x => pathTag x.1) | throw "expected one old path"
  let some text := (StringTable.mk old.pool).lookup idx | throw "unreadable old path"
  need (old.pool.extract idx (idx+text.size+1) == text.push 0 &&
    next.pool.extract idx (idx+text.size+1) == text.push 0) "incomplete original or copied name"
  return ⟨text,pool.pos+idx,relocated.pos+idx⟩

def protects (rs : List Span) (pos : Nat) : Bool :=
  rs.any fun r => r.pos ≤ pos && pos < r.pos+r.len

def spellingByte (text : ByteArray) (i : Fin (text.size+1)) : UInt8 :=
  (text.push 0)[i.val]'(by simp)

def wanted (r : Result src raw) (site : Nat) (text : ByteArray) (i : Fin (text.size+1)) : Option UInt8 :=
  if i.val<text.size && !(protects r.protectedRanges (site+i.val)) then some 88 else none

/-- Finite source byte and word-assignment permissions for one independently
selected spelling, through its terminator. No emitted buffer is inspected. -/
-- An omitted write and a write of the initial byte have identical point observations.
theorem omittedX : (none : Option UInt8) ≠ some 88 ∧ (none : Option UInt8).getD 88 = (some 88).getD 88 := by decide

def byteLaw (r : Result src raw) (site : Nat) (text : ByteArray) : E (PLift
    (∀ i : Fin (text.size+1), r.clean[site+i.val]? =
      some ((wanted r site text i).getD (spellingByte text i)))) := do
  let ⟨h⟩ ← demand (∀ i : Fin (text.size+1),
    byte src r.priorWords (site+i.val)=some (spellingByte text i) ∧
    (assigned r.words (site+i.val)).getD (spellingByte text i)=
      (wanted r site text i).getD (spellingByte text i)) "source ranges do not realize byte policy"
  return ⟨by
    intro i
    have old := (h i).1
    rw [byte_image,←r.raw_eq] at old
    rw [r.cleanStage,←byte_image,byte,old,Option.map_some,(h i).2]⟩

structure Observed (src raw : ByteArray) where
  result : Result src raw
  selected : Sites
  independentlyRead : sites result.before result.target=.ok selected
  atBoth : ∀ site ∈ [selected.original, selected.copy], ∀ i : Fin (selected.name.size+1),
    result.clean[site+i.val]?=some ((wanted result site selected.name i).getD (spellingByte selected.name i))

def observe (r : Result src raw) : E (Observed src raw) := do
  let ⟨s,ok⟩ ← getRead (sites r.before r.target)
  let ⟨left⟩ ← byteLaw r s.original s.name
  let ⟨right⟩ ← byteLaw r s.copy s.name
  return ⟨r,s,ok,by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact left
    · exact right⟩
end Moved
