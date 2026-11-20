"""Independently read the emitted bytes for the four frozen insertion controls."""
import hashlib, json, sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'runtime-symbol-runpath-choice-independent'))
sys.path.insert(0,str(here.parent/'runtime-runpath-choice-independent'))
from fixtures import elected
from elf_refs import decode
def observe(data):
    _,r=decode(data)
    return [[x for x in r if x[0] in (15,29)],[x for x in r if x[0] not in (15,29)],elected(data)]
if __name__=='__main__':
    inputs,outputs,expected=map(Path,sys.argv[1:])
    report=json.loads(expected.read_text())
    out=[]
    for i,case in enumerate(report['cases']):
        old=(inputs/f'case-{i}.elf').read_bytes();new=(outputs/f'removed-{i}.elf').read_bytes()
        assert hashlib.sha256(old).hexdigest()==case['source'] and hashlib.sha256(new).hexdigest()==case['output']
        paths,retained,names=observe(old)
        assert len(paths)==1 and observe(new)==[[],retained,names]
        out.append({'input':case['source'],'output':case['output'],'path':paths,'retained':retained,'names':names})
    print(json.dumps(out,indent=2))
