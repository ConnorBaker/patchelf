import JointChoice
namespace Patchelf.Research.JointWatch
open Elf Elf.ClassView Elf.StoredNeeded Apps

private theorem marked_ok (h : act = .ok x) : marked act = .ok ⟨x,h⟩ := by cases h; rfl
private theorem stored_ok (h : op = some x) : stored op = .ok ⟨x,h⟩ := by cases h; rfl
private theorem demanded {P : Prop} [Decidable P] (h : P) (msg : String) :
    Soname.demand P msg = .ok ⟨h⟩ := by simp [Soname.demand,h]

/-- Separate resource law for the numeric, first-linked-table source family. -/
theorem qualify_resources
    (r : Resources src s qs text force p os first.rows.size)
    (head : s.linked[0]? = some first) :
    ∃ q, qualify src s r.acquired qs text force = .ok q := by
  have ok := r.registered
  cases h : StoredObservation.registered src s r.acquired p.words first.rows.size text force with
  | error msg => simp [h,Except.isOk,Except.toBool] at ok
  | ok cert =>
    exact ⟨⟨(p,os,first.rows.size),r⟩,by
      simp only [qualify,marked_ok r.prepared,marked_ok r.spans,demanded r.slots,demanded r.scrub,
        stored_ok head,marked_ok h,bind,Except.bind,pure,Except.pure]⟩

theorem set_from_resources
    (r : Resources src s qs text force p os first.rows.size)
    (head : s.linked[0]? = some first) (raw : text.data.contains 0 = false)
    (ordinary : Unit → Except String ByteArray) :
    ∃ b, ∃ out : Checked src qs b s text force, readWatch src qs = .ok b ∧
      set src qs text force ordinary = .ok out.val.bytes := by
  obtain ⟨q,h⟩ := qualify_resources r head
  obtain ⟨before,read⟩ : ∃ before, readWatch src qs = .ok before := by
    by_cases empty : qs.isEmpty <;> simp [readWatch,elected,empty,r.spans,Functor.map,Except.map]
  obtain ⟨out,done_⟩ := set_useful raw r.acquired read h ordinary
  exact ⟨before,out,read,done_⟩
end Patchelf.Research.JointWatch
