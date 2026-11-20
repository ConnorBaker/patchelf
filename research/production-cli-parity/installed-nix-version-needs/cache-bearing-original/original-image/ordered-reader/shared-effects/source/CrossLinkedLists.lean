import CrossLinked
open Patchelf.Elf ClassView StoredNeeded NameWalk
open Patchelf.Research Soname
namespace CacheRoles

theorem linked_filter (v : View) (bs : ByteArray) (secs : List ClassView.Section) (state : LinkedState) :
    forIn secs state (linkedStep v bs) = forIn (secs.filter liveSection) state (linkedStep v bs) := by
  induction secs generalizing state with
  | nil => rfl
  | cons s ss ih =>
    by_cases live : liveSection s = true
    · simp only [List.filter_cons,live,↓reduceIte,List.forIn_cons]
      congr 1
      funext step
      cases step with
      | done r => rfl
      | yield r => exact ih r
    · have skip : linkedStep v bs s state = .ok (.yield state) := by
        unfold linkedStep PathNameSource.linkedStep
        rw [if_neg (show ¬(s.kind == 11 || s.kind == 6) = true from live)]
        rfl
      simp only [List.filter_cons,live,Bool.false_eq_true,↓reduceIte,List.forIn_cons,skip,bind,Except.bind]
      exact ih state

structure LinkedLists (v u : View) (src : ByteArray) (ws : Words)
    (is js : List ClassView.Section) (state : LinkedState) where
  result : LinkedState
  oldRead : forIn is state (linkedStep v src) = .ok result
  newRead : forIn js state (linkedStep u (emit src ws)) = .ok result

def crossLinkedLists (src : ByteArray) (ws : Words) (v u : View) (format : u.format = v.format) :
    Except String (LinkedLists v u src ws v.sections.toList u.sections.toList ⟨#[],#[]⟩) := do
  let r ← go (v.sections.toList.filter liveSection) (u.sections.toList.filter liveSection) ⟨#[],#[]⟩
  return ⟨r.result,(linked_filter ..).trans r.oldRead,(linked_filter ..).trans r.newRead⟩
where
  go (is js : List ClassView.Section) (state : LinkedState) : Except String (LinkedLists v u src ws is js state) := do
    match is,js with
    | [],[] => return ⟨state,rfl,rfl⟩
    | i::is,j::js =>
      let ⟨live⟩ ← demand (liveSection i = true) "unselected linked source"
      let ⟨next,oldStep,newStep⟩ ← crossLinkedStep src ws v u i j state format live
      let r ← go is js next
      return ⟨r.result,by simp only [List.forIn_cons,oldStep,bind,Except.bind,r.oldRead],by
        simp only [List.forIn_cons,newStep,bind,Except.bind,r.newRead]⟩
    | _,_ => throw "different linked role occurrence count"
end CacheRoles
#print axioms CacheRoles.crossLinkedLists
