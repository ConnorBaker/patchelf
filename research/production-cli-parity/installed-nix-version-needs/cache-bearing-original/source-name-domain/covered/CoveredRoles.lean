import CellCover
import Certify
import SonameProjection
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.Soname
namespace Patchelf.Research.ForceRole

def coveredRows (src text p : ByteArray) (xs ys : Words) (before after : Span)
    (rows : Array (Nat × Nat)) (oldEq : poolCells src xs before=p) :
    Except String (PLift (Covered src xs ys before after rows text)) := do
  let ⟨all⟩ ← VersionSupport.allFacts (fun r => rowCheck src text p xs ys before after r oldEq) rows.toList
  return ⟨fun r m => all r (by simpa using m)⟩

def fromPools (src text : ByteArray) (xs ys : Words) (vx : Licensed src xs []) (vy : Licensed src ys [])
    (old fresh : Span) (a b : Array (Nat × Nat)) (x y : PathStrings) (p q : ByteArray)
    (before : old.bytes (emit src xs)=p) (after : fresh.bytes (emit src ys)=q)
    (hx : pathRoleStrings p a=.ok x) (hy : pathRoleStrings q b=.ok y) :
    Except String (PLift (RoleOutcome.left text true a x=RoleOutcome.right b y)) := do
  let ⟨lo,hi⟩ ← demand (old.pos+old.len≤src.size ∧ fresh.pos+fresh.len≤src.size) "string table exceeds its source"
  have px := (poolCells_emitted vx lo).symm.trans before
  have py := (poolCells_emitted vy hi).symm.trans after
  let ⟨cover⟩ ← coveredRows src text p xs ys old fresh a px
  let ⟨rows,one,nonempty⟩ ← demand (b=a.map toRpath ∧ (a.filter (fun r => pathTag r.1)).size=1 ∧ text.isEmpty=false) "row shape or request differs"
  return ⟨by
    obtain ⟨read,names⟩ := covered_iff.mp cover
    obtain ⟨l,r,original,changed,agreement⟩ := forced _ _ _ a one read names nonempty
    rw [px] at original
    rw [py,←rows] at changed
    cases Except.ok.inj (original.symm.trans hx)
    cases Except.ok.inj (changed.symm.trans hy)
    simpa only [rows] using agreement⟩
end Patchelf.Research.ForceRole
