import StorageOwner
import EmptyRestore
import CaseVacant
import SymbolSupport
import Realized
open Patchelf Elf Encoder ClassView MappedPathSet StoredNeeded I386Image CLI FileTrailer
namespace OriginalField
open TypedPlaced
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def finishStored (src : ByteArray) (e : ElfFile) (s : PathNameSource)
    (reads : List Span) (tree : ElfFile) (okTree : tree.IsValid) (m : Moved.Image src)
    (same : m.before=s) (within : ∀ w ∈ m.combinedWords,w.1.pos+w.2.size≤m.base.size) :
    PoolSource.E {out : Moved.Image src // out.before=s ∧
      (∃ front, out.clean=front++src.extract (FileTrailer.split src e).body.size src.size) ∧
      finishBytes src e reads m.clean=.ok out.clean} := do
  let parts := input src e reads
  let holes := parts.holes.filter (hasData src)
  let ⟨own,owner⟩ ← DynamicStorage.owner m tree okTree
  let ⟨cut,change,bound⟩ ← demand (parts.body.size≤src.size ∧ m.file.size≠parts.body.size ∧ own.stop≤m.file.size)
    "source trailer or restored owner extent"
  have size : m.clean.size=m.file.size := by rw [m.fileActual];rfl
  have changed : (m.clean==parts.body)=false := by
    apply Bool.eq_false_iff.mpr;intro h
    exact change (size ▸ congrArg ByteArray.size (eq_of_beq h))
  let suffix := src.extract parts.body.size src.size
  let finish (out : Moved.Image src) (before : out.before=s)
      (tail : ∃ front, out.clean=front++suffix) (restoreEq : restore src e parts m.clean=.ok out.clean) :
      PoolSource.E {o : Moved.Image src // o.before=s ∧ (∃ front, o.clean=front++suffix) ∧
        finishBytes src e reads m.clean=.ok o.clean} := do
    let ⟨means⟩ ← Symbols.retained out
    have done : finishBytes src e reads m.clean=.ok out.clean := by
      obtain ⟨names,left,right⟩ := means
      change ownedSectionSymbols out.clean=.ok names at right
      simp only [finishBytes,show input src e reads=parts from rfl,restoreEq,left,right,bind,Except.bind,
        beq_self_eq_true,need,if_true,pure,Except.pure]
    return ⟨out,before,tail,done⟩
  match one : holes with
  | #[] =>
    let out : Moved.Image src := ⟨m.before,m.base++suffix,m.clean++suffix,m.combinedWords,m.original,by
      rw [m.clean_eq,ImageEncoding.appendWords _ _ _ within]⟩
    finish out same ⟨m.clean,rfl⟩ (by
      obtain ⟨pe,parsed,ownEq⟩ := owner
      exact CaseRestore.empty changed parsed (ownEq ▸ size ▸ bound) one cut)
  | #[r] =>
    let ⟨shape⟩ ← demand (own.ranges.any (fun z => r.start<z.stop && z.start<r.stop)=false ∧
      r.stop=r.start+1 ∧ r.stop≤m.file.size ∧ r.stop≤src.size ∧ m.file.byte r.start=some 0)
      "source populated byte intersects new owner or other backing"
    let rfit : r.start≤r.stop ∧ r.stop≤src.size ∧ r.stop≤m.base.size := by
      obtain ⟨_,unit,hi,lo,_⟩ := shape;exact ⟨by omega,lo,hi⟩
    let out := extended m r suffix rfit within
    finish out same ⟨_,rfl⟩ (by
      obtain ⟨pe,parsed,ownEq⟩ := owner
      obtain ⟨free,unit,hi,_,zero⟩ := shape
      have vacant := CaseRestore.vacant unit (by simpa only [m.fileActual] using zero)
      exact CaseRestore.fixed changed parsed (ownEq ▸ size ▸ bound) one
        (ownEq ▸ free) rfit.1 (size ▸ hi) cut (Or.inr vacant))
  | _ => throw "multiple populated trailer intervals"
end OriginalField
