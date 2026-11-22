import SectionRun
import RowPair
open Patchelf Elf ClassView StoredNeeded MappedPathSet StoredMeaning
namespace StoredSections
structure Related (raw : ByteArray) (l r : State) : Prop where
  symbols : r.2=l.2
  extents : r.1.map (·.extent)=l.1.map (·.extent)
  strings : r.1.map (fun a => observePathRole a.strings)=l.1.map (fun a => requested raw a.strings)

def one (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View) (f : Format) (sec : ClassView.Section)
    (l r : State) (previous : Related raw l r) : E {new : State × State //
    step v f src sec l=.ok (.yield new.1) ∧ step v f (emit src ws) sec r=.ok (.yield new.2) ∧ Related raw new.1 new.2} := do
  if eligible : sec.kind == 11 || sec.kind == 6 then
    let ⟨p,hp⟩ ← (StoredNeeded.stored v.sections[sec.link]?).mapError (fun _ => "missing linked string table")
    let ⟨fits⟩ ← demand (sec.file.pos+sec.file.len ≤ src.size ∧ p.file.pos+p.file.len ≤ src.size) "source linked extent"
    have ok : (sec.file.within src.size && p.file.within src.size)=true := by simp [Span.within,fits]
    if sym : sec.kind == 11 then
      let ⟨ns,old⟩ ← marked (StoredRunpath.names f (sec.file.bytes src) (p.file.bytes src))
      let ⟨live⟩ ← demand (Licensed src ws (symReads src f sec.file p.file)) "linked st_name or symbol spelling changes"
      have target := group_emit old fits.1 fits.2 live
      return ⟨(⟨l.1,l.2.push ns⟩,⟨r.1,r.2.push ns⟩),by
        simp only [step,eligible,if_true]
        simp [hp,ok,sym,old,need,bind,Except.bind,pure,Except.pure],by
        simp only [step,eligible,if_true]
        simp [hp,emit_size,ok,sym,target,need,bind,Except.bind,pure,Except.pure],
        ⟨congrArg (·.push ns) previous.symbols,previous.extents,previous.strings⟩⟩
    else
      let a := area sec f
      let ⟨old,oldRows⟩ ← marked (f.rows src a)
      let some j := old.findIdx? (·.1 == 29) | throw "original linked RUNPATH absent"
      let i := StoredMeaning.field src ws f a j .value
      let pair ← rowPair src ws f a p.file old raw i
      have rows := numeric_rows pair.numeric
      let left : PathNameRole := ⟨sec.file,0,[],old,p.file.bytes src,#[],pair.before,#[]⟩
      let right : PathNameRole := ⟨sec.file,0,[],values old i,PoolIndex.window src ws p.file,#[],pair.after,#[]⟩
      have off : (sec.kind==11)=false := Bool.eq_false_iff.mpr sym
      have oldRows' : f.rows src (area sec f) = .ok old := oldRows
      have rows' : f.rows (emit src ws) (area sec f) = .ok (values old i) := rows
      return ⟨(⟨l.1.push left,l.2⟩,⟨r.1.push right,r.2⟩),by
        simp only [step,eligible,if_true]
        simp [hp,ok,off,need,bind,pure,Except.bind,Except.pure,oldRows',pair.original,left],by
        simp only [step,eligible,if_true]
        simp [hp,emit_size,ok,off,need,bind,pure,Except.bind,Except.pure,rows',pair.fresh,right,PoolIndex.window_image],
        ⟨previous.symbols,by simp only [Array.map_push,previous.extents];rfl,
          by simp only [Array.map_push,previous.strings]; exact congrArg (Array.push _) pair.requested⟩⟩
  else return ⟨(l,r),by simp [step,eligible,bind,Except.bind,pure,Except.pure],by
    simp [step,eligible,bind,Except.bind,pure,Except.pure],previous⟩
end StoredSections
