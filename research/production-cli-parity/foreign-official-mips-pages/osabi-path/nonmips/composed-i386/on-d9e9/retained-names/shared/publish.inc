
theorem priorPublish_eq (args opts path src dst goal) :
    publishFlagFile args opts path src dst goal = priorPublish args opts path src dst goal := rfl
end Patchelf.CLI
