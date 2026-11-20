import CheckedGapInsertion
import WPSuccess
import RoleFacts
namespace ElfDenotation.InsertionContext
open Growth NameOnly.RuntimeCore DirectBoundary LocalRoles RoleCore Std.WP Lean.Order
theorem jmprel_elect_eq (a : Boundary src) (b : Boundary dst)
    (address : selector b.image.dynamic.rows 23 = selector a.image.dynamic.rows 23)
    (size : selector b.image.dynamic.rows 2 = selector a.image.dynamic.rows 2) :
    WatchPolicy.jmprel.elect dst b = WatchPolicy.jmprel.elect src a := by
  simp only [WatchPolicy.elect,address,size]
set_option experimental.vcgen true in
theorem observed_width (read : observe src b w = .ok v) : v.watched.size = w.size := by
  apply Triple.post_of_ok (E := fun _ => True) _ trivial read
  vcgen [observe,require]
  rw [extentBytes_size]
  exact (mapExtent_fields (by assumption)).2
end ElfDenotation.InsertionContext

namespace ElfDenotation.CheckedGapInsertion
open Growth DirectBoundary InsertionContext LocalRoles RoleCore Std.WP Lean.Order
set_option experimental.vcgen true in
private theorem context_read {b : Boundary src}
    {v : {view : View // view.ordered = entries b.image ∧ GNURoleQuery.Answers b.hash (GNURoleQuery.roles b.image) view.gnu}} (read : meaning b w = .ok v) :
    InsertionContext.observe src b w = .ok v.val.context := by
  apply Triple.post_of_ok (E := fun _ => True) _ trivial read
  vcgen [meaning,require]
  assumption

theorem Effect.watched {before : Boundary src} {after : Boundary dst} (effect : Effect before after request w) :
    ∃ old new, InsertionContext.observe src before w = .ok old ∧
      InsertionContext.observe dst after w = .ok new ∧
      new.watched = old.watched ∧ new.watched.size = w.size := by
  obtain ⟨a,b,ra,rb,same⟩ := effect
  have read := context_read rb
  exact ⟨a.val.context,b.val.context,context_read ra,read,
    congrArg (fun x => x.context.watched) same,observed_width read⟩
end ElfDenotation.CheckedGapInsertion
