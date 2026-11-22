import Attach
import Shorter
import GateLaws
open Patchelf Elf ClassView MappedPathSet CLI
namespace Shorter

theorem inspected (src s text force) : @inspect src s text force = @Certified.inspect src s text force := by
  funext out empty
  exact InspectReview.matched src s text force out empty

theorem finished (src s text force) : @finishKnown src s text force = @Certified.finishKnown src s text force := by
  funext candidate recover
  simp only [finishKnown,Certified.finishKnown,inspected]
  rfl

theorem afterIdentity (src s text force) : @remaining src s text force = @Certified.remaining src s text force := by
  funext ordinary recover
  simp only [remaining,Certified.remaining,finished] <;> rfl

theorem complete (src text e force) : storedMode? src text e force = storedMode src text e force := by
  rw [Certified.actual_eq]
  simp only [storedMode,Certified.storedMode,afterIdentity]
  rfl

theorem publicChooser (src source text force ordinary recover) :
    chooser src source text force ordinary recover = chooseSet src source text force ordinary recover := by
  rw [← Certified.chooser_eq]
  cases source with
  | none => rfl
  | some s => simp only [chooser,Certified.chooser,inspected,afterIdentity] <;> rfl

end Shorter
