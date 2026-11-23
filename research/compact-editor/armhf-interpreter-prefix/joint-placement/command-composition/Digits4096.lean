module
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Basic
public import Init
public theorem CommandLaw.fourDigits : ("4096".toSlice.takeWhile Char.isDigit).copy.toList = ['4','0','9','6'] := by
  unfold String.Slice.takeWhile
  iterate 4
    rw [String.Slice.takeWhile.go.eq_def]
    change (String.Slice.takeWhile.go "4096".toSlice Char.isDigit _).copy.toList = _
  rw [String.Slice.takeWhile.go.eq_def]
  decide +kernel
public theorem CommandLaw.untrimmed : "4096".dropWhile (fun c => c == ' ' || ('\t' ≤ c && c ≤ '\r')) = "4096".toSlice := by
  unfold String.dropWhile String.Slice.dropWhile
  rw [String.Slice.dropWhile.go.eq_def]
  rfl
