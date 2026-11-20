import OwnerWindow
import RelocationWindow
import GrowingCaller
open Patchelf.Elf Encoder ClassView StoredNeeded
open Patchelf.Research.MappedWire
namespace FixedOrigin.Relocations.Independent
open Version Normal

structure OwnerRead (e : ElfFile) (dst : ByteArray) (i : Nat) where
  span : Span
  bound : i < e.sections.size
  fit : span.pos+span.len ≤ dst.size
  seen : span.bytes dst = (e.sections[i]'bound).writeContent

structure OwnerReads (e : ElfFile) (dst : ByteArray) where
  size : Nat
  sized : dst.size = size
  read : (i : Nat) → Except String (OwnerRead e dst i)

def encodedOwners (p : Core src text) : OwnerReads p.a.file.parsed.elf p.raw :=
  ⟨_,encodeBody_size_eq _,fun i => do
    let w ← originalWindow p.a.file.resources p.a.table i
    let same := w.window.exact p.view.coherent p.view.apart
    return ⟨w.span,w.bound,same.1,same.2⟩⟩

def restoredOwners (p : Core src text) : OwnerReads p.a.file.parsed.elf p.out := by
  have stop := Nat.add_sub_of_le p.a.q.ordered
  have fit : p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ src.size := by rw [stop]; exact p.a.q.oldFit
  have room : p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ encodedFileSize p.a.table.placed := by rw [stop]; exact p.a.q.clear.1
  refine ⟨_,(fill_size fit (by simpa [encodeBody_size_eq] using room)).trans (encodeBody_size_eq _),fun i => ?_⟩
  exact do
    let w ← originalWindow p.a.file.resources p.a.table i
    let same := restored_window p.view src p.a.r p.a.q.ordered p.a.q.oldFit p.a.q.clear w.window
    return ⟨w.span,w.bound,same.1,same.2⟩

/-- Selection and equality here read only original data; target queries concern
    planned PHT geometry, never predicted relocation payloads. -/
def ownerPayload (src : ByteArray) (e : ElfFile) (q : OwnerReads e dst)
    (a b : View) (pr : Relocations.Program dst b) (va n : Nat) : Except String
    (PLift (a.runtimeBytes none src va n = b.runtimeBytes none dst va n)) := do
  let some i := e.sections.findIdx? (fun s => s.addr.val == va && s.encodedSize == n)
    | throw "no exact original relocation owner"
  let ⟨s,hi,fit,read⟩ ← q.read i
  let ⟨oldBytes,oldRead⟩ ← marked (a.runtimeBytes none src va n)
  let ⟨oldEq⟩ ← ensure ((oldBytes == (e.sections[i]'hi).writeContent) = true)
    "original selected relocation owner bytes differ"
  let ⟨target,backRead⟩ ← marked (b.backingWith q.size (ph b pr.wire) va n)
  let ⟨geometry⟩ ← ensure (target.pos=s.pos ∧ target.len=s.len)
    "relocation owner no longer backs its source address"
  have back : b.backingWith q.size (ph b pr.wire) va n = .ok s := by
    have eq : target=s := by cases target; cases s; simp_all
    exact backRead.trans (congrArg Except.ok eq)
  letI : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq
  have old : a.runtimeBytes none src va n = .ok (e.sections[i]'hi).writeContent :=
    oldRead.trans (congrArg Except.ok (eq_of_beq oldEq))
  have backing : b.backing dst va n = .ok s :=
    (Patchelf.Research.SonameAllocation.planned_backing b dst q.size _ q.sized pr.fields va n).trans back
  return ⟨by
    rw [old]
    simp only [View.runtimeBytes,View.runtimeOrigin,backing,read,pure,Except.pure,bind,Except.bind]⟩
end FixedOrigin.Relocations.Independent
#print axioms FixedOrigin.Relocations.Independent.ownerPayload
