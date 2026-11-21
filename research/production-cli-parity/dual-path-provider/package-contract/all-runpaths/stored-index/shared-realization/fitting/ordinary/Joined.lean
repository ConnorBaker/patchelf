import FitWriter

open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded StoredRunpath RetagPackage
namespace PackageRpath.Fitting
open Action Stored CanonicalFitting

private instance : DecidableEq Span := fun a b => by cases a; cases b; simp only [Span.mk.injEq]; infer_instance
private def readAt (label : String) (x : Except ε α) : Except String {a // x = .ok a} :=
  match x with | .error _ => .error label | .ok a => .ok ⟨a,rfl⟩

def tagPlan (s : Selection) : Words := if s.tag == .rpath then [] else writes s.tagAt

theorem sameImage (s : Selection) (r : Rights src [] old linked)
    (force : opts.forceRpath = true) (pool : s.poolAt = r.pool.pos)
    (limit : s.hi = s.lo+n) (room : r.pool.pos+s.lo+n < src.size)
    (tags : tagWords r.head r.rows = tagPlan s) (tagRoom : s.tagAt+8 ≤ src.size)
    (frameTag : Licensed src (tagWords r.head r.rows) [⟨r.pool.pos+s.lo,n+1⟩]) :
    s.image opts src w = emit src (words r w s.lo n) := by
  rw [emittedAt r w s.lo n room frameTag,tags]
  simp only [Selection.image,force,ite_true,tagPlan,pool,limit,Nat.add_assoc]
  split
  · rfl
  · rw [emitted tagRoom]; rfl

/-- The prior path stage and guarded package constructor produce exactly the same buffer.
    All tests are on the input, selected coordinates, or source-indexed assignment permissions. -/
def bound (opts : Options) (src w : ByteArray) (keep : List Span := []) :
    Except String {p : ParsedElf × {out // Effect src w out keep} //
      parse src = .ok p.1 ∧ replaceMultiplePathsBytes opts src p.1.elf w = .ok (.bytes p.2.val) ∧
      guarded src w keep = .ok p.2} := do
  let ⟨pe,hparse⟩ ← readAt "source parser" (parse src)
  let ⟨s,normal⟩ ← select opts src w pe.elf
  let ⟨⟨(),_,_,r⟩,acq⟩ ← readAt "original readers" (original src)
  let ⟨(),owned⟩ ← readAt "original owner or symbol extent" (ownership r w)
  let text? := (StringTable.mk (r.pool.bytes src)).lookup s.lo
  match he : text? with
  | none => throw "original path unreadable"
  | some text => do
    if one : r.rows.filter path = [(s.tag.encodeU64.toNat,s.lo)] then
      if align : opts.forceRpath = true ∧ s.poolAt = r.pool.pos ∧ s.hi = s.lo+text.size ∧
          r.pool.pos+s.lo+text.size < src.size ∧ tagWords r.head r.rows = tagPlan s ∧
          s.tagAt+8 ≤ src.size ∧ Licensed src (tagWords r.head r.rows) [⟨r.pool.pos+s.lo,text.size+1⟩] ∧
          w.size ≤ text.size then
        let ⟨force,pool,limit,room,tags,tr,fr,fit⟩ := align
        have hp := preparedAt r w one (by assumption) fit
        let ws := words r w s.lo text.size
        let ⟨h,hu⟩ ← readAt "original row permissions" (useWords r w keep ws (by rw [Fitting.seen,one]; rfl))
        let out := (⟨emit src ws,h.down⟩ : {b // Effect src w b keep})
        return ⟨(pe,out),hparse,by rw [normal,sameImage s r force pool limit room tags tr fr],
          by simp [guarded,acq,owned,use,hp,hu,out,ws,Bind.bind,Except.bind,Except.pure,Pure.pure]⟩
      else throw "source placements or tag license differ"
    else throw "selected original path rows differ"
  
#print axioms bound
end PackageRpath.Fitting
