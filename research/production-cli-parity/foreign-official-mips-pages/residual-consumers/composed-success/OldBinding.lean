import Previous
namespace Patchelf.Elf.ClassView
attribute [local irreducible] view View.dynamicStrings StoredRunpath.setWithCapacity
  StoredRunpath.samePath replaceSlot insertDynamicString retainedPathStorage linuxMips32
  appendedPath mipsPathVersions mipsPathSource View.setInterpreter retainMipsRoles
  mipsPathObjects retainRuntimeRelocations need
theorem prior_binding : priorSetClassPath = setClassPath := by
  funext input text force interp page keepOld
  delta priorSetClassPath setClassPath
  delta priorSetClassPath.match_1 replaceSlot.match_11
    priorSetClassPath.match_4 storedPathIndices.match_3
    priorSetClassPath.match_6 replaceSlot.match_1
    priorSetClassPath.match_8 StoredRunpath.setWithCapacity.match_1
  rfl
end Patchelf.Elf.ClassView
