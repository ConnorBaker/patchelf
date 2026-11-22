import SectionPair
open Patchelf Elf ClassView StoredNeeded
namespace StoredSections

private def traverse (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View) (f : Format)
    (ss : List ClassView.Section) (l r : State) (agree : Related raw l r) : E {last : State × State //
    forIn ss l (step v f src)=.ok last.1 ∧ forIn ss r (step v f (emit src ws))=.ok last.2 ∧ Related raw last.1 last.2} := do
  match ss with
  | [] => return ⟨(l,r),rfl,rfl,agree⟩
  | head::rest =>
    let ⟨(a,b),old,fresh,sites⟩ ← one src ws raw v f head l r agree
    let ⟨last,left,right,final⟩ ← traverse src ws raw v f rest a b sites
    return ⟨last,by simp [List.forIn_cons,old,bind,Except.bind,left],by simp [List.forIn_cons,fresh,bind,Except.bind,right],final⟩

def fromOriginal (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View) (f : Format) :
    E {last : State × State // run v f src=.ok last.1 ∧ run v f (emit src ws)=.ok last.2 ∧ Related raw last.1 last.2} := do
  let ⟨last,old,fresh,sites⟩ ← traverse src ws raw v f v.sections.toList ⟨#[],#[]⟩ ⟨#[],#[]⟩ ⟨rfl,rfl,by simp⟩
  return ⟨last,by simpa only [run,Array.forIn_toList] using old,by simpa only [run,Array.forIn_toList] using fresh,sites⟩
end StoredSections
#print axioms StoredSections.fromOriginal
