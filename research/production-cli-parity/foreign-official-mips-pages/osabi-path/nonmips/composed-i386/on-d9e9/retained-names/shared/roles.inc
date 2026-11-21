theorem priorRefs_eq (pool rows) : refStrings pool rows = priorRefs pool rows := rfl
theorem priorLinked_eq (v bs) : View.dynamicStrings v bs = View.priorLinked v bs := rfl
theorem priorMapped_eq (v bs layers origin) : View.mappedRefs v bs layers origin = View.priorMapped v bs layers origin := rfl
theorem priorRuntime_eq (v bs) : runtimeStrings v bs = priorRuntime v bs := rfl
theorem priorRoles_eq (v bs) : View.stringRoles v bs = View.priorRoles v bs := rfl
theorem priorCheck_eq (src dst req renames) : checkPathStringRoles src dst req renames = priorCheck src dst req renames := rfl
end Patchelf.Elf.ClassView
