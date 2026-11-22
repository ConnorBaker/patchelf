module
public import OrderedPayload
import all OrderedPayload
import all OSPathFrame
@[expose] public section
open Patchelf Elf ClassView StoredRunpath
namespace Moved.Publication
theorem noPayloads (h : view src=.ok v) (k : selectors v.segments.toList=[]) : osPathPayloads src=.ok #[] := by
  rw [as_loop h,projected,k]
  rfl
end Moved.Publication
