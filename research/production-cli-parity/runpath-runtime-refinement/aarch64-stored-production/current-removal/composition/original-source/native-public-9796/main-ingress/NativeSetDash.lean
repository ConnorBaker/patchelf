module
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
public theorem Patchelf.Research.NativeSetIngress.literal_dash : "--set-rpath".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--set-rpath".toSlice)).2
  exact ⟨"-set-rpath", by simp⟩
