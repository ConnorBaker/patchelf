import Editor.ResolutionView
import Batteries.Tactic.OpenPrivate

namespace IndependentNote
open Editor Editor.Header Editor.ResolutionNote
open private originAt from Editor.ResolutionView

/-- Select LOAD bytes at the note's virtual address for the requested memory
    extent. The note's declared file offset and size belong to another reader. -/
def memoryOrigin (size : Nat) (ps : Array Entry) (p : Entry) (page : Nat) :=
  originAt size ps {p with file := ⟨p.file.pos,p.extent⟩} page

private def byte (src : ByteArray) (ps : Array Entry) (page va : Nat) : Option UInt8 := do
  let l ← pageOwner ps page va
  guard (l.info &&& 4 != 0 && l.file.len ≤ l.extent)
  if let some pos := fileOrigin l page va (va+1) then return ← src[pos]?
  guard (l.va+l.file.len ≤ va && va < l.va+l.extent)
  return 0

def memory (src : ByteArray) (ps : Array Entry) (p : Entry) (page : Nat) : Option ByteArray := do
  if let some a := memoryOrigin src.size ps p page then return a.bytes src
  guard (compatible ps page)
  let mut b := ByteArray.empty
  for i in [:p.extent] do b := b.push (← byte src ps page (p.va+i))
  return b

theorem from_origin (h : memoryOrigin src.size ps p q = some a) :
    memory src ps p q = some (a.bytes src) := by simp [memory,h]

/-- Every success of the original equal-width, contiguous mapping is preserved. -/
theorem inherited {p : Entry} (same : p.file.len = p.extent)
    (h : originAt src.size ps p q = some a) : memory src ps p q = some (a.bytes src) := by
  apply from_origin
  obtain ⟨_,_,⟨_,len⟩,_,extent,_,_,_⟩ := p
  change len = extent at same
  subst extent
  exact h

def active (ps : Array Entry) (p : Entry) := p.kind == 4 && p.extent != 0 && covered ps p &&
  (p.alignment < 4 || p.alignment &&& (p.alignment-1) == 0)

def recognized (src : ByteArray) (ps : Array Entry) (q : Nat) (p : Entry) : Option (Option ByteArray) := do
  unless active ps p do return none
  return (scan (format src) (← memory src ps p q) p.alignment).1.head?

/-- The patched loader stops at the first recognized owner/type, including
    terminating the search if that descriptor fails its two-NUL check. -/
def first (src : ByteArray) (ps : Array Entry) (q : Nat) : List Entry → Option (Option ByteArray)
  | [] => some none
  | p::rest => do
    if let some d ← recognized src ps q p then return if validDescriptor d then some d else none
    first src ps q rest

theorem first_at {pre post : List Entry} (skip : ∀ p ∈ pre, recognized src ps q p = some none)
    (hit : recognized src ps q p = some (some d)) :
    first src ps q (pre ++ p::post) = some (if validDescriptor d then some d else none) := by
  induction pre with
  | nil => simp [first,hit]
  | cons x xs ih => simp [first,skip x (.head _),ih (fun r hr => skip r (.tail _ hr))]

def loader (src : ByteArray) (page : Nat) : Option (Option ByteArray) := do
  let (_,ps) ← (Section.rows src true).toOption
  guard (compatible ps page)
  first src ps page ps.toList

structure Meaning where
  named : Option (Option ByteArray)
  loaderByPage : List (Option (Option ByteArray))
  carriers : Carriers ByteArray

/-- Keep the nominal bytes, the virtual bytes on each modeled page and the
    two elected answers. Incompatible page sizes have no loader answer. -/
def observe (src : ByteArray) : Option Meaning := do
  let ((_,ps),(_,ss)) ← (readDirectory src).toOption
  let scope ← (Section.inSections src ss).toOption
  let s ← (scope.lookup? sectionName).toOption
  let named := s.map fun n => (scan (format src) (n.file.bytes src) 4 true).1.head?
  let byPage ← pageSizes.mapM fun q => if compatible ps q then some <$> first src ps q ps.toList else pure none
  let sections := (ss.toList.filter (·.kind == 7)).map (·.file.bytes src)
  let programs := (ps.toList.filter (·.kind == 4)).map fun p =>
    (p.file.bytes src,pageSizes.map (memory src ps p))
  return ⟨named,byPage,(sections,programs)⟩

end IndependentNote
