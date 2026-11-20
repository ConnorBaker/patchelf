import ElectedPublication
namespace Patchelf.Research.NativeSetFile.Elected
open Elf CLI ClassView StoredRunpath StoredNeeded

structure Located (src text : ByteArray) where
  view : View
  reading : Read
  trace : List Span
  index : Nat
  source : Source view src text reading trace index

def fact (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error "original source fails stored qualification"

private theorem formatEq (a b : Format) (eq : (a == b) = true) : a = b := by
  rcases a with ⟨aw,ab⟩; rcases b with ⟨bw,bb⟩
  cases aw <;> cases ab <;> cases bw <;> cases bb <;> first | rfl | contradiction

def locate (src text : ByteArray) : Except String (Located src text) := do
  let ⟨v,sv⟩ ← marked (view src)
  let ⟨(h,ss),hh⟩ ← marked ((header src.size).run src)
  let ⟨rs,hr⟩ ← marked (h.rows src)
  let ⟨sym,hs⟩ ← marked (h.symbol src.size rs)
  let ⟨ns,hn⟩ ← marked (names h.v.format (sym.file.bytes src) ((h.commonPool rs).bytes src))
  let r : Read := ⟨h,rs,sym,ns⟩
  let p := makePlan src r ss
  let ⟨fmt⟩ ← fact (v.format == h.v.format)
  let ⟨eligible⟩ ← fact ((v.format == h.v.format && !text.isEmpty && !text.data.contains 0 && !rs.any (fun (t,_) => t == 15 || t == 29)) = true)
  let ⟨_,ref⟩ ← marked (refStrings ((h.commonPool rs).bytes src) rs.toArray)
  let ⟨room⟩ ← fact (rs.length+1 < h.capacity)
  let ⟨following⟩ ← fact ((h.row src (rs.length+1)).1 = 0)
  let ⟨i,_⟩ ← stored (PathIndex.choose #[p.site] text p.site)
  let ⟨fit⟩ ← fact (i < min p.site.pool.bytes.size (256^p.site.field.len))
  let ⟨yes⟩ ← fact (PathIndex.fits #[p.site] text p.site.field i = true)
  let ⟨indexFit⟩ ← fact (i < 256^(h.field rs.length .value).len)
  let ⟨tagFit⟩ ← fact (29 < 256^(h.field rs.length .tag).len)
  let ⟨first⟩ ← fact (∀ j : Fin i, PathIndex.fits #[p.site] text p.site.field j = false)
  let ⟨denotes⟩ ← fact ((StringTable.mk ((h.commonPool rs).bytes src)).lookup i = some text)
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
  return ⟨v,r,ss,i,qual⟩

structure Admitted (src text : ByteArray) extends Located src text where
  original : SourceFile src
  records : (qualifyingRecords source).isOk = true
  elected : (electedResources source).isOk = true
  sourceValid : (validateBytesAtPools src reading.head.dyn.link reading.sym.link).isOk = true

def admit (src text : ByteArray) : Except String (Admitted src text) := do
  let e ← locate src text
  let ⟨_,recEq⟩ ← marked (qualifyingRecords e.source)
  let ⟨_,checkEq⟩ ← marked (electedResources e.source)
  let ⟨valid⟩ ← fact ((validateBytesAtPools src e.reading.head.dyn.link e.reading.sym.link).isOk = true)
  let ⟨wide⟩ ← fact (src[4]? = some 2)
  let ⟨little⟩ ← fact (src[5]? = some 1)
  let ⟨machine⟩ ← fact (src[18]? = some 183)
  let ⟨cache⟩ ← fact ((ClassView.view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true)
  return ⟨e,⟨wide,little,machine,cache⟩,by simp [recEq,Except.isOk,Except.toBool],
    by simp [checkEq,Except.isOk,Except.toBool],valid⟩

theorem Admitted.setPrint (a : Admitted src text) : ∃ middle refs, SetPrint src text middle a.reading refs :=
  source_set_print a.source a.original a.records a.elected a.sourceValid

#print axioms Admitted.setPrint
end Patchelf.Research.NativeSetFile.Elected
