module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

namespace JointIndex
theorem single (h : Licensed src ws reads) (hw : (s,b) ∈ ws) : Licensed src [(s,b)] reads := by
  obtain ⟨fit,len,_⟩ := h.1 (s,b) hw
  constructor
  · intro w mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fit,len,?_⟩
    intro j
    simp [assigned,j.isLt]
  · intro r hr
    refine ⟨(h.2 r hr).1,?_⟩
    intro w mem
    obtain rfl := List.mem_singleton.mp mem
    exact (h.2 r hr).2 (s,b) hw

private theorem first {xs : List α} {p q : α → Bool} (h : xs.find? p = some i) (ok : q i = true) :
    xs.find? (fun a => p a && q a) = some i := by
  obtain ⟨yes,as,bs,rfl,no⟩ := List.find?_eq_some_iff_append.mp h
  exact List.find?_eq_some_iff_append.mpr ⟨by simp [yes,ok],as,bs,rfl,by
    intro a ha
    have hp : p a = false := by simpa using no a ha
    simp [hp]⟩

private theorem oldWord (h : Claimed src opts f s a [])
    (keep : Licensed src [(s.word,a.2)] reads) : Claimed src opts f s a reads := by
  refine ⟨h.1,?_⟩
  obtain ⟨_,has⟩ := h
  unfold representation at has ⊢
  by_cases eq : a.1 = action opts a.1
  · rw [if_pos eq] at has ⊢; exact has
  · rw [if_neg eq] at has ⊢
    cases found : s.choose (action opts a.1).2 (permits src [] f s) with
    | none => simp [found] at has
    | some i =>
      have bytes := Option.some.inj (by simpa only [found,Option.map_some] using has)
      have permitted : permits src reads f s i = true := by simp [permits,bytes,keep]
      simp [Site.choose,permits] at found
      exact (show (s.choose (action opts a.1).2 (permits src reads f s)).map _ = _ from by
        rw [show s.choose (action opts a.1).2 (permits src reads f s) = some i from first found permitted]
        simp [bytes])

private theorem oldAssignment (h : Aligned (fun s a => Claimed src opts f s a []) ss asgn)
    (allows : ∀ w ∈ writes ss asgn, Licensed src [w] reads) :
    Aligned (fun s a => Claimed src opts f s a reads) ss asgn := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (oldWord head (allows _ List.mem_cons_self))
      (ih (fun w h => allows w (List.mem_cons_of_mem _ h)))

theorem same_success (h : Useful src opts frame false) :
    ∃ dst, (setFramed src opts frame false).map Subtype.val = .ok dst ∧
      (setFramed src opts frame true).map Subtype.val = .ok dst := by
  obtain ⟨f,sites,aux,ss,a,shape,old,lic⟩ := h
  simp only [Bool.false_eq_true,ite_false] at old
  have new := oldAssignment old (fun w hw => single lic hw)
  exact ⟨emit src (writes sites a),by
    simp [setFramed,marked_ok shape,assign_claim old,lic,Bind.bind,Except.bind,pure,Except.pure,Except.map],by
    simp [setFramed,marked_ok shape,assign_claim new,lic,Bind.bind,Except.bind,pure,Except.pure,Except.map]⟩
end JointIndex
