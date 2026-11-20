module
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
public theorem Patchelf.Research.SonamePublication.literal_dash : "--set-soname".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--set-soname".toSlice)).2
  exact ⟨"-set-soname", by simp⟩
