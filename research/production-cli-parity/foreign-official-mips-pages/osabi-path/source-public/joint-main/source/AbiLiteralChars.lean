module
import all Init.Data.Iterators.Basic
import all Init.Data.String.Basic
import Init.Data.Iterators.Lemmas.Consumers.Loop
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Slice
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
import all Init.Data.String.Lemmas.Pattern.Char
set_option cbv.warning false
set_option maxRecDepth 16384
namespace GroupDispatch
attribute [local cbv_opaque] Std.Iter.any
attribute [local cbv_opaque] Std.Shrink.inflate Std.Shrink.deflate
public theorem sysvChars : "SYSV".startsWith "@" = false ∧ "SYSV".contains '�' = false := by
  constructor <;> cbv <;> iterate 7 (first | (rw [Std.Iter.any_eq_match_step]; cbv; try simp only [Std.Shrink.inflate_deflate]; try cbv) | skip)
public theorem linuxChars : "Linux".startsWith "@" = false ∧ "Linux".contains '�' = false := by
  constructor <;> cbv <;> iterate 7 (first | (rw [Std.Iter.any_eq_match_step]; cbv; try simp only [Std.Shrink.inflate_deflate]; try cbv) | skip)
end GroupDispatch
