import Exact
open Patchelf Elf ClassView
namespace OwnerAblation
theorem exact_insert : @Historical.insertDynamicString = @ClassView.insertDynamicString := by
  funext src text tag prepend interp page keepOld replacePath fitted extend soname mips
  have owners : Historical.transportOwners = ClassView.transportOwners :=
    funext fun v => funext fun s => funext fun out => funext fun ms => exact_owner v s out ms
  unfold Historical.insertDynamicString ClassView.insertDynamicString
  rw [owners]
  rfl
end OwnerAblation
#print axioms OwnerAblation.exact_insert
