import RestoreForecast
import CaseVacant
import CleanupWords
open Patchelf Elf Encoder ClassView MappedPathSet StoredNeeded I386Image CLI FileTrailer
namespace TypedPlaced
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] Adapter.ofElfFile ImageEncoding.assignments Moved.Image.model
private theorem placed (src raw : ByteArray) (o : Options) (e : ElfFile) (s : PathNameSource) :
    placedPathPool o src e s raw = (do
      let v ← (Adapter.ofElfFile e).mapError reprStr
      let parts ← inputs src e s
      let out ← restore src e parts (encodeBody (layout o e s v raw))
      need ((← ownedSectionSymbols src) == (← ownedSectionSymbols out)) "changed section symbol"
      return out) := by
  simp only [placedPathPool,inputs,layout,bind_assoc,pure_bind]
  rfl

private theorem inputBody (src : ByteArray) (e : ElfFile) (s : PathNameSource)
    (h : inputs src e s=.ok parts) : parts.body=(FileTrailer.split src e).body := by
  unfold inputs at h
  have bindOK {α β : Type} {b : β} {x : Except String α} {f : α → Except String β} (h : (x >>= f) = .ok b) :
      ∃ a, f a=.ok b := by cases x <;> first | contradiction | exact ⟨_,h⟩
  obtain ⟨_,ok⟩ := bindOK h
  cases ok
  rfl

def restored (src raw : ByteArray) (o : Options) (e : ElfFile) (s : PathNameSource)
    (old : pathNameSource src=.ok (some s)) : PoolSource.E {m : Moved.Image src //
      m.before=s ∧ (∃ front, m.clean=front++src.extract (FileTrailer.split src e).body.size src.size) ∧
      placedPathPool o src e s raw=.ok m.clean} := do
  let ⟨v,ad⟩ ← getRead ((Adapter.ofElfFile e).mapError reprStr)
  let tree := layout o e s v raw
  let m := body src raw o e s old v
  let ⟨parts,input⟩ ← getRead (inputs src e s)
  let holes := parts.holes.filter (hasData src)
  match one : holes with
  | #[r] =>
    let ⟨own,owner⟩ ← projectedOwner m
    let ⟨shape⟩ ← demand (parts.body.size≤src.size ∧
      m.file.size≠parts.body.size ∧ own.stop≤m.file.size ∧
      own.ranges.any (fun z => r.start<z.stop && z.start<r.stop)=false ∧
      r.stop=r.start+1 ∧ r.stop≤m.file.size ∧ r.stop≤src.size ∧ m.file.byte r.start=some 0)
      "source and placed section geometry do not preserve the populated byte"
    have size : m.clean.size=m.file.size := by rw [m.fileActual];rfl
    let rfit : r.start≤r.stop ∧ r.stop≤src.size ∧ r.stop≤m.base.size := by
      obtain ⟨_,_,_,_,unit,hi,lo,_⟩ := shape;exact ⟨by omega,lo,hi⟩
    have within : ∀ w ∈ m.combinedWords, w.1.pos+w.2.size≤m.base.size := by
      simpa only [m,body,zeroBytes_size,tree] using ImageEncoding.inRange tree
    let out := extended m r (src.extract parts.body.size src.size) rfit within
    let ⟨means⟩ ← out.owners
    have tail : ∃ front, out.clean=front++src.extract (FileTrailer.split src e).body.size src.size := by
      have original := inputBody src e s input
      refine ⟨src.copySlice r.start m.clean r.start (r.stop-r.start),?_⟩
      change _++src.extract parts.body.size src.size=_
      rw [original]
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
      rw [placed]
      change ownedSectionSymbols out.clean=.ok names at right
      change restore src e parts (encodeBody tree)=.ok out.clean at restored
      simp only [ad,input,restored,left,right,bind,Except.bind,beq_self_eq_true,need,if_true,pure,Except.pure,tree]⟩
  | _ => throw "expected one populated interval"
end TypedPlaced
