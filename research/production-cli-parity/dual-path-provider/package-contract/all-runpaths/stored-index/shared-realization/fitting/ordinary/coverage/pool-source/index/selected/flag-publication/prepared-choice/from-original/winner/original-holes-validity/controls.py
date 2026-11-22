"""Recreate the registered originals, exact requests, source qualifiers, and selected bytes."""
import hashlib
import json
import runpy
from pathlib import Path

here=Path(__file__).resolve().parent
def digest(b):return hashlib.sha256(b).hexdigest()
def check(installed,root,run,lean,full):
    fixture=runpy.run_path(str(here.parent/'class-effect/fixture.py'))
    baseline=runpy.run_path(str(here.parent/'replay.py'))
    geo=runpy.run_path(str(baseline['parent']['publication']/'replay.py'))
    z=installed.read_bytes()
    assert digest(z)=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
    z=geo['zero_comment'](z)
    files={name:geo['with_os'](z,int(name),1) for name in ['40','43']}
    files['added']=fixture['sampled'](fixture['original']())
    def mark(data,i):
        b=bytearray(data);assert b[i]==0;b[i]=171
        return bytes(b)
    files['43-mark']=mark(files['43'],983144)
    files['small-mark']=mark(files['added'],3671)
    files['small-mark-tail']=files['small-mark']+b'example-payload-trailer'
    expect=json.loads((here/'controls.json').read_text())
    for case,raw in files.items():
        inp=root/(case+'.src');out=root/(case+'.out');inp.write_bytes(raw)
        request='Z' if case in ['added','small-mark','small-mark-tail'] else '$ORIGIN/../lib'
        result=run(lean,'--run','OriginalCase.lean',inp,request,out)
        got={'source':digest(raw),'request':request,'rows':result.strip().splitlines(),'selected':digest(out.read_bytes()) if out.is_file() else None}
        assert got==expect['cases'][case],(case,got)
    for label,record in expect['issued'].items():
        case,offset=label.split('/')
        data=mark(files[case],int(offset))
        inp=root/(label.replace('/','-')+'.marked');out=inp.with_suffix('.issued')
        inp.write_bytes(data)
        message=run(lean,'--run','Issued.lean',inp,out).strip()
        assert dict(source=digest(data),message=message,issued=digest(out.read_bytes()))==record,label
    if full:
        measured=run(lean,'--run','MarkTest.lean',root/'added.src','small').strip().splitlines()
        assert measured==expect['smallEndpoints']
        for key,read in expect['largeEndpoints'].items():
            case,offset=key.split('/')
            got=run(lean,'--run','Endpoint.lean',root/(case+'.src'),offset,'0').strip()
            assert got==read,(key,got)
        read=run(lean,'--run','MarkTest.lean',root/'43-mark.src','43').strip().splitlines()
        assert read==expect['marked43Trailer']
        inp=root/'43-last.src';inp.write_bytes(mark(files['43'],1101855))
        read=run(lean,'--run','MarkTest.lean',inp,'43').strip().splitlines()
        assert read==expect['last43Trailer']
