def beforeDescriptor (names : List (Nat × ByteArray)) (trace : Option (ByteArray → IO Unit)) :=
  ResolutionSearch.previous ResolutionSearch.searchHint ResolutionSearch.readableFile names trace
theorem actualDescriptor : beforeDescriptor = @ResolutionSearch.descriptor := by
  funext names trace
  exact ResolutionSearch.both _ _ names trace
abbrev previousBuild := @withResolver beforeDescriptor
theorem cache_fn : @previousBuild = @build := by
  change @withResolver beforeDescriptor = @build
  rw [actualDescriptor]
  rfl
end Editor.ResolutionCache
#print axioms Editor.ResolutionCache.cache_fn
