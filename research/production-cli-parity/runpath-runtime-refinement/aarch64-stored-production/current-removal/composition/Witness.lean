import Sequence
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.ClassView.StoredRunpath

deriving instance DecidableEq for Span
def fact (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error "original source fails stored qualification"

private theorem formatEq (a b : Format) (eq : (a == b) = true) : a = b := by
  rcases a with ⟨aw,ab⟩; rcases b with ⟨bw,bb⟩
  cases aw <;> cases ab <;> cases bw <;> cases bb <;> first | rfl | contradiction

def witness (src text : ByteArray) : Except String Nat := do
  let ⟨v,sv⟩ ← marked (view src)
  let ⟨(h,ss),hh⟩ ← marked ((header src.size).run src)
  let ⟨rs,hr⟩ ← marked (h.rows src)
  let ⟨sym,hs⟩ ← marked (h.symbol src.size rs)
  let ⟨ns,hn⟩ ← marked (names h.v.format (sym.file.bytes src) (h.pool.file.bytes src))
  let r : Read := ⟨h,rs,sym,ns⟩
  let p := makePlan src r ss
  let ⟨fmt⟩ ← fact (v.format == h.v.format)
  let ⟨eligible⟩ ← fact ((v.format == h.v.format && !text.isEmpty && !text.data.contains 0 && !rs.any (fun (t,_) => t == 15 || t == 29)) = true)
  let ⟨_,ref⟩ ← marked (refStrings (h.pool.file.bytes src) rs.toArray)
  let ⟨room⟩ ← fact (rs.length+1 < h.dyn.file.len/h.v.format.dynamic.size)
  let ⟨following⟩ ← fact ((h.row src (rs.length+1)).1 = 0)
  let ⟨i,_⟩ ← stored (PathIndex.choose #[p.site] text p.site)
  let ⟨fit⟩ ← fact (i < min p.site.pool.bytes.size (256^p.site.field.len))
  let ⟨yes⟩ ← fact (PathIndex.fits #[p.site] text p.site.field i = true)
  let ⟨indexFit⟩ ← fact (i < 256^(h.field rs.length .value).len)
  let ⟨tagFit⟩ ← fact (29 < 256^(h.field rs.length .tag).len)
  let ⟨first⟩ ← fact (∀ j : Fin i, PathIndex.fits #[p.site] text p.site.field j = false)
  let ⟨denotes⟩ ← fact ((StringTable.mk (h.pool.file.bytes src)).lookup i = some text)
  let ⟨licence⟩ ← fact (Licensed src (PathIndex.words v.format [(p.site,i)] ++ p.fixed) p.frame)
  let ⟨old⟩ ← fact (PathIndex.fits #[p.site] text p.site.field p.site.old = false)
  have chosen : PathIndex.Candidate #[p.site] text p.site i := Or.inr ⟨old,fit,yes,fun j lt => first ⟨j,lt⟩⟩
  have prepared : read src = .ok (r,ss) := by
    simp [StoredRunpath.read,hh,hr,hs,hn,r,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have qual : Source v src text r ss i := by
    refine ⟨sv,?_,hh,hr,hs,hn,?_,room,following,tagFit,indexFit,denotes,?_⟩
    · exact formatEq _ _ fmt
    · simp [StoredRunpath.prepare,prepared,r,ref,room,following,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rw [if_pos eligible]
    · refine ⟨⟨rfl,?_⟩,licence⟩
      intro x j mem
      obtain ⟨rfl,rfl⟩ := List.mem_singleton.mp mem
      exact ⟨chosen,fun _ => rfl⟩
  let t := h.field rs.length .tag
  let frame := (r.added i).stopFrame ss
  let ⟨pathless⟩ ← fact (rs.filter DynamicRows.retained = rs)
  let ⟨fit⟩ ← fact (t.pos+t.len ≤ src.size)
  let ⟨zero⟩ ← fact (t.bytes src = encode h.v.format t.len 0)
  let ⟨frames⟩ ← fact (∀ k : Fin frame.length, let q := frame[k]; (∃ l : Fin p.frame.length, p.frame[l] = q) ∨
    (q.pos+q.len ≤ src.size ∧ (q.pos+q.len ≤ t.pos ∨ t.pos+t.len ≤ q.pos)))
  let ⟨cells⟩ ← fact (∀ j : Fin rs.length, ∀ idx : Fin 2, let key := ([Slot.tag,.value] : List Slot)[idx.val];
    let span := h.field j key
    ∃ l : Fin frame.length, frame[l].pos ≤ span.pos ∧ span.pos+span.len ≤ frame[l].pos+frame[l].len)
  have back : Reversal src r ss i := by
    refine ⟨pathless,fit,zero,?_,?_⟩
    · dsimp only
      intro q mem
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (show q ∈ frame from mem)
      rcases frames ⟨k,hk⟩ with ⟨l,eq⟩ | apart
      · left; exact eq ▸ List.getElem_mem (l := p.frame) l.isLt
      · exact .inr apart
    · intro j key member
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem member
      obtain ⟨l,lo,hi⟩ := cells j ⟨k,hk⟩
      exact ⟨_,List.getElem_mem l.isLt,lo,hi⟩
  have _ := source_sequence (page:=4096) (keepOld:=false) qual back
  return i

def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "input text")
  let i ← IO.ofExcept (witness (← IO.FS.readBinFile file) text.toUTF8)
  IO.println s!"original source proves public set then independent removal, fresh names and repeat identity at stored index {i}"
#print axioms StoredRunpath.source_sequence
