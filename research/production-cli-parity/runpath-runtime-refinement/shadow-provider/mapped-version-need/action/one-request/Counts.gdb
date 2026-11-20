set pagination off
set confirm off
set debuginfod enabled off
set print thread-events off
python
import gdb,json
counts={}
class Counter(gdb.Breakpoint):
    def __init__(self,name):
        self.short=name
        super().__init__("lp_patchelf_Patchelf_Elf_MappedRequirements_"+name,internal=True)
        counts[name]=0
    def stop(self):
        counts[self.short]+=1
        return False
for name in ("elect","Source_goal","Source_meaning","Source_value","repairGoal","prepareRepair","Repaired_verify"):
    try: Counter(name)
    except gdb.error: pass
end
run
python print("COUNTS",json.dumps(counts,sort_keys=True))
