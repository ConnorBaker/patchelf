attribute [local irreducible] identify view activeWorlds View.runtimeNameCounts64 View.runtimeBytes
  View.mappedDynamic View.dynamicExtents View.mappedPool Format.rows pathRoleStrings StoredRunpath.names
theorem unchanged (use : ProgramTableUse) (src : ByteArray) : pathNameSourceFor use src = previous use src := by
  cases identified : identify (src.extract 0 16) with
  | error => simp [pathNameSourceFor,previous,identified]
  | ok f =>
    unfold pathNameSourceFor previous
    simp only [identified,pure_bind]
    split
    · rfl
    · cases hv : view src <;>
        simp only [bind,Except.bind,pure,Except.pure,PathNameReads.interpret,PathNameReads.file]
      rfl
end ReaderComparator
