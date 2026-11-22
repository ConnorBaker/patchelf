import RestoreForecast
import CaseVacant
import SymbolSupport
import Placement
open Patchelf Elf Encoder ClassView MappedPathSet StoredNeeded I386Image CLI FileTrailer
namespace OriginalField
open TypedPlaced
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private def encoded (src : ByteArray) (s : PathNameSource) (old : pathNameSource src=.ok (some s))
    (tree : ElfFile) : Moved.Image src :=
  ⟨s,zeroBytes (encodedFileSize tree),encodeBody tree,ImageEncoding.assignments tree,old,ImageEncoding.render tree⟩

def completed (src : ByteArray) (e : ElfFile) (s : PathNameSource)
    (old : pathNameSource src=.ok (some s)) (reads : List Span) (tree : ElfFile) :
    PoolSource.E {m : Moved.Image src // m.before=s ∧
      (∃ front, m.clean=front++src.extract (FileTrailer.split src e).body.size src.size) ∧
      finish src e reads tree=.ok m.clean} := do
  let ⟨okTree⟩ ← demand tree.IsValid "invalid planned typed tree"
  let m := encoded src s old tree
  let parts := input src e reads
  let holes := parts.holes.filter (hasData src)
  match one : holes with
  | #[r] =>
    let ⟨own,owner⟩ ← encodedOwner tree okTree
    let ⟨shape⟩ ← demand (parts.body.size≤src.size ∧
      m.file.size≠parts.body.size ∧ own.stop≤m.file.size ∧
      own.ranges.any (fun z => r.start<z.stop && z.start<r.stop)=false ∧
      r.stop=r.start+1 ∧ r.stop≤m.file.size ∧ r.stop≤src.size ∧ m.file.byte r.start=some 0)
      "source and placed section geometry do not preserve the populated byte"
    have size : m.clean.size=m.file.size := by rw [m.fileActual];rfl
    let rfit : r.start≤r.stop ∧ r.stop≤src.size ∧ r.stop≤m.base.size := by
      obtain ⟨_,_,_,_,unit,hi,lo,_⟩ := shape;exact ⟨by omega,lo,hi⟩
    have within : ∀ w ∈ m.combinedWords, w.1.pos+w.2.size≤m.base.size := by
      simpa only [m,encoded,zeroBytes_size] using ImageEncoding.inRange tree
    let out := extended m r (src.extract parts.body.size src.size) rfit within
    let ⟨means⟩ ← Symbols.retained out
    have tail : ∃ front, out.clean=front++src.extract (FileTrailer.split src e).body.size src.size := by
      refine ⟨src.copySlice r.start m.clean r.start (r.stop-r.start),?_⟩
      change _++src.extract parts.body.size src.size=_
      rfl
    return ⟨out,rfl,tail,by
      obtain ⟨pe,parsed,ownEq⟩ := owner
      obtain ⟨cut,change,bound,free,unit,hi,lo,zero⟩ := shape
      have changed : (m.clean==parts.body)=false := by
        apply Bool.eq_false_iff.mpr;intro h
        have same := congrArg ByteArray.size (eq_of_beq h)
        exact change (size ▸ same)
      have vacant := CaseRestore.vacant unit (by simpa only [m.fileActual] using zero)
      have restored := CaseRestore.fixed (old:=e) changed parsed (ownEq ▸ size ▸ bound) one
        (ownEq ▸ free) rfit.1 (size ▸ hi) cut (Or.inr vacant)
      obtain ⟨names,left,right⟩ := means
      change ownedSectionSymbols out.clean=.ok names at right
      change restore src e parts (encodeBody tree)=.ok out.clean at restored
      simp only [finish,parts] at restored ⊢
      simp only [restored,left,right,bind,Except.bind,beq_self_eq_true,need,if_true,pure,Except.pure]⟩
  | _ => throw "expected one populated interval"
end OriginalField
