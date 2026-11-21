module
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
namespace ModeIngress
public theorem output_dash : "--output".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--output".toSlice)).2
  exact ⟨"-output", by simp⟩
public theorem force_dash : "--force-rpath".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--force-rpath".toSlice)).2
  exact ⟨"-force-rpath", by simp⟩
end ModeIngress
