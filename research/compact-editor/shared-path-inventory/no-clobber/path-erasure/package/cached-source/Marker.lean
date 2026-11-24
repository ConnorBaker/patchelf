import Editor.ResolutionCache
open Editor Editor.ResolutionNote
namespace CachedSource
theorem markerGone {src : ByteArray} (empty : inspect src = .ok ⟨none,[]⟩) : Dynamic.cacheMarker src = false := by
  unfold Dynamic.cacheMarker
  simp only [empty,Except.toOption,Option.all_some,Option.isSome_none,List.isEmpty_nil,Bool.not_true,Bool.or_false,
    Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' 0 [:src.size].size = indices
  induction indices with
  | nil => rfl
  | cons i rest ih => simp only [List.forIn_cons]; split <;> first | rfl | exact ih
end CachedSource
