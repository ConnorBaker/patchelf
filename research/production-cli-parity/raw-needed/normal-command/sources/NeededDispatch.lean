module
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Lemmas.Pattern.String.ForwardPattern
public theorem Patchelf.Research.RawNeededCommand.add_dash : "--add-needed".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--add-needed".toSlice)).2
  exact ⟨"-add-needed",by simp⟩
public theorem Patchelf.Research.RawNeededCommand.remove_dash : "--remove-needed".startsWith "-" = true := by
  apply (String.Slice.Pattern.ForwardSliceSearcher.startsWith_iff
    (pat := "-".toSlice) (s := "--remove-needed".toSlice)).2
  exact ⟨"-remove-needed",by simp⟩
