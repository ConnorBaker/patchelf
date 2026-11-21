"""Generate exact historical symbols from Git, then bind and kernel-check both sides."""
from pathlib import Path
import subprocess

def sources(repo, out, here):
    pin="05e9f42c5f5c5eb84786982133cd09ba6c45e64f"
    s=subprocess.check_output(["git","-C",repo,"show",pin+":lean/Patchelf/Elf/MixedPathSpelling.lean"],text=True)
    oldslot=s[s.index("def chooseSlot"):s.index("def mixedPathPlan")].replace("def chooseSlot","def previousSlot")
    oldbody=s[s.index("def mixedPathPlan"):s.index("end Patchelf")].replace("def mixedPathPlan","def previousPlan").replace("def mixedPathSpelling","def previousSpelling").replace("← mixedPathPlan","← previousPlan").replace(":= chooseSlot",":= previousSlot")
    for name,marker,fragment in [("ExactSlot","-- GENERATED_PREVIOUS_SLOT",oldslot),("ExactCaller","-- GENERATED_PREVIOUS_PLAN_AND_SPELLING",oldbody)]:
        (out/(name+".lean")).write_text((here/(name+".lean.in")).read_text().replace(marker+"\n",fragment))
    (out/"OriginalBinding.lean").write_text("import Patchelf.Elf.MixedPathSpelling\nopen Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements\nnamespace CapacityComparison\n"+oldslot+oldbody+
"""example : @previousSlot = @chooseSlot := rfl
example : previousPlan = mixedPathPlan := rfl
theorem binding : previousSpelling = mixedPathSpelling := rfl
end CapacityComparison
#print axioms CapacityComparison.binding
""")
