import PreparedSource
import Capacity
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
abbrev allocator (b text : ByteArray) (page : Nat) :=
  insertDynamicString b text 15 false none page false true (mipsPath := true)

/-- The original declarations determine a realizable pool and the reached
allocator continuation. The latter still enrolls further output consumers. -/
theorem materialized (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (h : SourceLayout o b text refs page) :
    ∃ (p : PlacementImage) (es : List Assignment) (finish : ByteArray → Except String ByteArray) (out : ByteArray),
      prepareInsertion b text 15 false none page false true none false false true=.ok (.placed p finish) ∧
      Profile p (o.move b text) es ∧ p.emit=.ok out ∧ allocator b text page=finish out ∧
      out.size=b.size+advance o.v b (o.area b text) (max 1 page) ∧
      (o.move b text).file.bytes out=o.pool.file.bytes b++text.push 0 ∧
      (∀ q, Query p (o.move b text) es q → p.format.read out q.pos q.len=readEdits b o.f es q) ∧
      (∀ q, Frame p (o.move b text) es q → (Surfaced p q).bytes out=q.bytes b) := by
  obtain ⟨w,finish,chosen,_,es,words,widths⟩ := prepared o b text refs page h
  let p : PlacementImage := ⟨o.f,b,b,w,o.cut b,advance o.v b (o.area b text) (max 1 page),#[o.move b text]⟩
  have ⟨cut,fit⟩ := fit_after o b text (max 1 page) h.fileRoom
  have hp : Profile p (o.move b text) es := ⟨words,rfl,rfl,cut,fit,widths⟩
  obtain ⟨out,em,size,pool,scalar,frame⟩ := image p (o.move b text) es hp
  refine ⟨p,es,finish,out,chosen,hp,em,?_,size,pool,scalar,frame⟩
  change prepareInsertion b text 15 false none page false true none false false true >>= Insertion.run = _
  rw [chosen]
  change (p.emit >>= finish)=_
  rw [em]; rfl

theorem publicPlacement (original b text : ByteArray) (o : Origins) (page : Nat)
    (originalView : view original=.ok v) (cleans : mipsPathSource v original false=.ok b)
    (h : SourceLayout o b text refs page) :
    ∃ (finish : ByteArray → Except String ByteArray) (out : ByteArray), allocator b text page=finish out ∧
      mipsGrowthWith original text 15 (fun src => allocator src text page)=
        mipsGrowthWith original text 15 (fun _ => finish out) ∧
      out.size=b.size+advance o.v b (o.area b text) (max 1 page) ∧
      (o.move b text).file.bytes out=o.pool.file.bytes b++text.push 0 := by
  obtain ⟨_,_,finish,out,_,_,_,done_,size,pool,_⟩ := materialized o b text refs page h
  refine ⟨finish,out,done_,?_,size,pool⟩
  unfold mipsGrowthWith
  cases hh : mipsPathVersions original <;> simp only [originalView,cleans,done_,bind,Except.bind]
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.materialized
#print axioms Patchelf.Research.Growth.publicPlacement
