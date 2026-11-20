import SourceRow
import TableIdentity
import Mathlib.Logic.Equiv.Fin.Basic
open Patchelf.Elf Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.Encoder
namespace Patchelf.Elf.ResolutionCache

private def keep {n : Nat} (p x : Fin (n+1)) (h : x ≠ p) := (finSuccAboveEquiv p).symm ⟨x,h⟩
private theorem keep_wire {n : Nat} (p x : Fin (n+1)) (h : x ≠ p) :
    (keep p x h).val = (if x > p then x.val-1 else x.val) ∧
    p.succAbove (keep p x h) = x := by
  have back := congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨x,h⟩)
  change p.succAbove (keep p x h) = x at back
  have wire := retainedTableIndex p (keep p x h)
  rw [back] at wire
  exact ⟨wire.symm,back⟩

structure DirectEdge (src : ByteArray) (e : ElfFile) where
  owner : Nat
  dest : Nat
  target : Nat
  compact : Nat
  removed : Nat
  acquired : ∃ live, cacheOwner src e = .ok (some (removed,live))
  origin : (readU32 (src.extract (e.header.shoff.val + owner*64) (e.header.shoff.val + (owner+1)*64)) 44).toNat = target
  rank : (if owner < removed then owner else owner-1) = dest
  referentRank : compact = (if target > removed then target-1 else target)
  physical :
    let slot := e.header.shoff.val + (if owner < removed then owner else owner-1)*64
    let row := src.extract (e.header.shoff.val + owner*64) (e.header.shoff.val + (owner+1)*64)
    ∃ b, compactRow e src row removed slot = .ok (true,b) ∧
      ∀ buf : ByteArray, slot+64 ≤ buf.size → (readU32 (splice buf slot b) (slot+44)).toNat = compact

private def survivors (count gone i j : Nat) (hi : i < count) (ne : i ≠ gone)
    (above : gone < j) (within : j < count) :
    { r : Nat × Nat // (if i < gone then i else i-1) = r.1 ∧ r.2 = (if j > gone then j-1 else j) } := by
  let n := count-1
  have sz : n+1 = count := by dsimp [n]; omega
  let p : Fin (n+1) := ⟨gone,sz ▸ Nat.lt_trans above within⟩
  let x : Fin (n+1) := ⟨i,sz ▸ hi⟩
  let y : Fin (n+1) := ⟨j,sz ▸ within⟩
  have nx : x ≠ p := fun h => ne (congrArg Fin.val h)
  have ny : y ≠ p := Fin.ne_of_gt (show p < y from above)
  refine ⟨((keep p x nx).val,(keep p y ny).val),?_,(keep_wire p y ny).1⟩
  rw [(keep_wire p x nx).1]
  change _ = if gone < i then i-1 else i
  split <;> split <;> omega

private theorem decrement (t : UInt32) (gone next : Nat) (above : gone < t.toNat)
    (rank : next = (if t.toNat > gone then t.toNat-1 else t.toNat)) :
    (t-1).toNat = next := by
  have one : (1 : UInt32) ≤ t := UInt32.le_iff_toNat_le.mpr (Nat.zero_lt_of_lt above)
  rw [UInt32.toNat_sub_of_le t 1 one,rank,if_pos above]
  rfl

private theorem physicalFrom (e : ElfFile) (src : ByteArray) (note i next : Nat)
    (eligible : sourceField e src note i)
    (wire : ((readU32 (src.extract (e.header.shoff.val+i*64) (e.header.shoff.val+(i+1)*64)) 44)-1).toNat = next) :
    let pos := e.header.shoff.val + (if i < note then i else i-1)*64
    let row := src.extract (e.header.shoff.val+i*64) (e.header.shoff.val+(i+1)*64)
    ∃ b, compactRow e src row note pos = .ok (true,b) ∧ ∀ buffer : ByteArray, pos+64 ≤ buffer.size →
      (readU32 (splice buffer pos b) (pos+44)).toNat = next := by
  obtain ⟨b,h,reads⟩ := sourceField_read e src note i eligible
  exact ⟨b,h,fun buffer fits => (congrArg UInt32.toNat (reads buffer fits)).trans wire⟩

private def derive (src : ByteArray) (e : ElfFile) (i gone : Nat)
    (live : Option ClassView.RuntimeCacheNote)
    (h : cacheOwner src e = .ok (some (gone,live))) (hsrc : sourceField e src gone i) : DirectEdge src e := by
  let row := src.extract (e.header.shoff.val+i*64) (e.header.shoff.val+(i+1)*64)
  let t := readU32 row 44
  have bound := hsrc
  obtain ⟨hi,ne,_,_,_,_,above,within,_,_⟩ := bound
  let positions := survivors e.sections.size gone i t.toNat hi ne above within
  have wire := decrement t gone positions.val.2 above positions.property.2
  exact ⟨i,positions.val.1,t.toNat,positions.val.2,gone,⟨live,h⟩,rfl,
    positions.property.1,positions.property.2,physicalFrom e src gone i _ hsrc wire⟩
def acquire (src : ByteArray) (e : ElfFile) (i : Nat) : Except String (DirectEdge src e) := do
  match h : cacheOwner src e with
  | .ok (some (gone,live)) =>
    if ok : sourceField e src gone i then return derive src e i gone live h ok
    else throw "ineligible original row"
  | _ => throw "no unique cache owner"
end Patchelf.Elf.ResolutionCache

#print axioms Patchelf.Elf.ResolutionCache.acquire
