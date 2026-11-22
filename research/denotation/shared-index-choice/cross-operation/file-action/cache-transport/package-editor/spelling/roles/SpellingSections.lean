import SectionRun
import SpellingRows
open Patchelf Elf ClassView StoredNeeded MappedPathSet StoredMeaning
namespace SpellingRoles.Sections
open StoredSections
structure Related (pairs : List Names) (l r : State) : Prop where
  symbols : r.2=l.2
  extents : r.1.map (·.extent)=l.1.map (·.extent)
  strings : r.1.map (fun a => a.strings)=l.1.map (fun a => a.strings.map (nameAction pairs))

def one (src : ByteArray) (ws : Words) (pairs : List Names) (v : View) (f : Format) (sec : ClassView.Section)
    (l r : State) (previous : Related pairs l r) : E {new : State × State //
    StoredSections.step v f src sec l=.ok (.yield new.1) ∧ StoredSections.step v f (emit src ws) sec r=.ok (.yield new.2) ∧ Related pairs new.1 new.2} := do
  if eligible : sec.kind == 11 || sec.kind == 6 then
    let ⟨p,hp⟩ ← (StoredNeeded.stored v.sections[sec.link]?).mapError (fun _ => "missing linked string table")
    let ⟨fits⟩ ← insist (sec.file.pos+sec.file.len ≤ src.size ∧ p.file.pos+p.file.len ≤ src.size) "source linked extent"
    have ok : (sec.file.within src.size && p.file.within src.size)=true := by simp [Span.within,fits]
    if sym : sec.kind == 11 then
      let ⟨ns,old⟩ ← marked (StoredRunpath.names f (sec.file.bytes src) (p.file.bytes src))
      let ⟨live⟩ ← insist (Licensed src ws (symReads src f sec.file p.file)) "linked st_name or symbol spelling changes"
      have target := group_emit old fits.1 fits.2 live
      return ⟨(⟨l.1,l.2.push ns⟩,⟨r.1,r.2.push ns⟩),by
        simp only [StoredSections.step,eligible,if_true]
        simp [hp,ok,sym,old,need,bind,Except.bind,pure,Except.pure],by
        simp only [StoredSections.step,eligible,if_true]
        simp [hp,emit_size,ok,sym,target,need,bind,Except.bind,pure,Except.pure],
        ⟨congrArg (·.push ns) previous.symbols,previous.extents,previous.strings⟩⟩
    else
      let a := area sec f
      let ⟨old,oldRows⟩ ← marked (f.rows src a)
      let qs := nextRows src ws f a old
      let ⟨live⟩ ← insist (Numeric src ws f a qs) "linked DYNAMIC flags or stop changed"
      let ⟨names,oldNames,newNames⟩ ← strings src ws p.file pairs old qs
      have rows := numeric_rows live
      let left : PathNameRole := ⟨sec.file,0,[],old,p.file.bytes src,#[],names,#[]⟩
      let right : PathNameRole := ⟨sec.file,0,[],qs,p.file.bytes (emit src ws),#[],names.map (nameAction pairs),#[]⟩
      have off : (sec.kind==11)=false := Bool.eq_false_iff.mpr sym
      have oldRows' : f.rows src (area sec f) = .ok old := oldRows
      have rows' : f.rows (emit src ws) (area sec f) = .ok (qs) := rows
      return ⟨(⟨l.1.push left,l.2⟩,⟨r.1.push right,r.2⟩),by
        simp only [StoredSections.step,eligible,if_true]
        simp [hp,ok,off,need,bind,pure,Except.bind,Except.pure,oldRows',oldNames,left],by
        simp only [StoredSections.step,eligible,if_true]
        simp [hp,emit_size,ok,off,need,bind,pure,Except.bind,Except.pure,rows',newNames,right],
        ⟨previous.symbols,by simp only [Array.map_push,previous.extents];rfl,
          by simp [Array.map_push,previous.strings,right,left]⟩⟩
  else return ⟨(l,r),by simp [StoredSections.step,eligible,bind,Except.bind,pure,Except.pure],by
    simp [StoredSections.step,eligible,bind,Except.bind,pure,Except.pure],previous⟩

private def traverse (src : ByteArray) (ws : Words) (pairs : List Names) (v : View) (f : Format)
    (ss : List ClassView.Section) (l r : State) (agree : Related pairs l r) : E {last : State × State //
    forIn ss l (StoredSections.step v f src)=.ok last.1 ∧ forIn ss r (StoredSections.step v f (emit src ws))=.ok last.2 ∧ Related pairs last.1 last.2} := do
  match ss with
  | [] => return ⟨(l,r),rfl,rfl,agree⟩
  | head::rest =>
    let ⟨(a,b),old,fresh,sites⟩ ← one src ws pairs v f head l r agree
    let ⟨last,left,right,final⟩ ← traverse src ws pairs v f rest a b sites
    return ⟨last,by simp [List.forIn_cons,old,bind,Except.bind,left],by simp [List.forIn_cons,fresh,bind,Except.bind,right],final⟩

def fromOriginal (src : ByteArray) (ws : Words) (pairs : List Names) (v : View) (f : Format) :
    E {last : State × State // StoredSections.run v f src=.ok last.1 ∧ StoredSections.run v f (emit src ws)=.ok last.2 ∧ Related pairs last.1 last.2} := do
  let ⟨last,old,fresh,sites⟩ ← traverse src ws pairs v f v.sections.toList ⟨#[],#[]⟩ ⟨#[],#[]⟩ ⟨rfl,rfl,by simp⟩
  return ⟨last,by simpa only [StoredSections.run,Array.forIn_toList] using old,by simpa only [StoredSections.run,Array.forIn_toList] using fresh,sites⟩
end SpellingRoles.Sections
