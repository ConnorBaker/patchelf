module
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
public theorem Patchelf.Research.NeededPublic.literal_dash : "--replace-needed".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--replace-needed".toSlice)).2
  exact ⟨"-replace-needed", by simp⟩
