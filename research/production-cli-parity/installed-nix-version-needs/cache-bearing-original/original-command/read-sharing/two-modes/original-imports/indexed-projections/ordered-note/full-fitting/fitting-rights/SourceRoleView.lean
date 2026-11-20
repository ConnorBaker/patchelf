import ScheduleRights
open Patchelf.Elf ClassView
namespace FitRights
theorem selectedView (chosen : pathNameSource src = .ok (some s)) : view src = .ok s.view := by
  unfold pathNameSource at chosen
  cases idn : identify (src.extract 0 16) with
  | error why =>
    simp [idn,pure,Except.pure] at chosen
  | ok f =>
    simp only [idn,pure_bind] at chosen
    split at chosen
    · change Except.ok none = Except.ok (some s) at chosen; cases chosen
    · obtain ⟨v,selected,rest⟩ := stepOk chosen
      obtain ⟨_,_,rest⟩ := stepOk rest
      split at rest
      · obtain ⟨_,_,rest⟩ := stepOk rest
        obtain ⟨_,_,rest⟩ := stepOk rest
        cases rest; exact selected
      · cases rest; exact selected
end FitRights
