import NameRights
import SourceNameCells
import Certify
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.Soname
namespace Patchelf.Research.ForceRole
private def requested (src text : ByteArray) (ws : Words) (valid : Licensed src ws []) (pool : Span) (i : Nat) :
    Option (PLift (Spelling src ws pool i text)) := do
  let ⟨ends⟩ ← (if h : i+text.size+1≤pool.len then some (PLift.up h) else none)
  let ⟨clean⟩ ← (if h : (StringTable.findNullFrom text 0 0).getD text=text then some (PLift.up h) else none)
  ws.attach.findSome? fun w =>
    let start := pool.pos+i
    let j := start-w.val.1.pos
    if ok : w.val.1.pos+j=start ∧ w.val.2.extract j (j+text.size+1)=text.push 0 then
      some ⟨assignedSpelling valid w.property ok.1 ends clean ok.2⟩
    else none

private def occurrence (src text : ByteArray) (xs ys : Words) (valid : Licensed src ys [])
    (pool : Span) (r : Nat × Nat) :
    Except String (PLift (pathStringTag r.1=true → if pathTag r.1 then Spelling src ys pool r.2 text
      else ∃ b, Spelling src xs pool r.2 b ∧ Spelling src ys pool r.2 b)) := do
  if tagged : pathStringTag r.1=true then
    if path : pathTag r.1=true then
      let some ⟨spells⟩ := requested src text ys valid pool r.2 | throw "missing original spelling assignment"
      return ⟨fun _ => by simpa only [if_pos path] using spells⟩
    else
      let some b := (StringTable.mk (pool.bytes src)).lookup r.2 | throw "unreadable original retained spelling"
      let s : Span := ⟨pool.pos+r.2,b.size+1⟩
      let ⟨bounds,clean,bytes,first,last⟩ ← demand (r.2+b.size+1≤pool.len ∧
        (StringTable.findNullFrom b 0 0).getD b=b ∧ s.bytes src=b.push 0 ∧ Licensed src xs [s] ∧ Licensed src ys [s])
        "retained original spelling conflicts with an assignment"
      return ⟨fun _ => by rw [if_neg path]; exact ⟨b,retainedSpelling first bounds clean bytes,retainedSpelling last bounds clean bytes⟩⟩
  else return ⟨fun h => False.elim (tagged h)⟩

def fromRows (src text : ByteArray) (xs ys : Words) (valid : Licensed src ys []) (pool : Span) (rows : Array (Nat × Nat)) :
    Except String (PLift (ReferenceCells src xs ys pool rows text)) := do
  let ⟨bound⟩ ← demand (pool.pos+pool.len≤src.size) "string pool extends past source"
  let ⟨rights⟩ ← VersionSupport.allFacts (occurrence src text xs ys valid pool) rows.toList
  return ⟨⟨bound,fun r member => rights r (by simpa using member)⟩⟩

def fromPool (src text : ByteArray) (xs ys : Words) (vx : Licensed src xs []) (vy : Licensed src ys [])
    (span : Span) (a b : Array (Nat × Nat)) (x y : PathStrings) (p q : ByteArray)
    (before : span.bytes (emit src xs)=p) (after : span.bytes (emit src ys)=q)
    (hx : pathRoleStrings p a=.ok x) (hy : pathRoleStrings q b=.ok y) :
    Except String (PLift (RoleOutcome.left text true a x=RoleOutcome.right b y)) := do
  let ⟨rhs⟩ ← fromRows src text xs ys vy span a
  let ⟨rows,one,nonempty⟩ ← demand (b=a.map toRpath ∧ (a.filter (fun r => pathTag r.1)).size=1 ∧ text.isEmpty=false) "row shape or request differs"
  return ⟨by
    have px := (poolCells_emitted vx rhs.1).symm.trans before
    have py := (poolCells_emitted vy rhs.1).symm.trans after
    obtain ⟨l,r,original,changed,agreement⟩ := forced _ _ _ a one rhs.effects.1 rhs.effects.2 nonempty
    rw [px] at original
    rw [py,←rows] at changed
    cases Except.ok.inj (original.symm.trans hx)
    cases Except.ok.inj (changed.symm.trans hy)
    simpa only [rows] using agreement⟩
end Patchelf.Research.ForceRole
