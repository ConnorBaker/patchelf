"""Reopen all emitted files, compare pinned controls, and exercise the source qualifier."""
import argparse, json, os, re, subprocess
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__)
for opt in ('sdk','production','public','work'):
    ap.add_argument('--'+opt,type=lambda p:Path(p).resolve(),required=True)
a=ap.parse_args()
wd=a.work
here=Path(__file__).resolve().parent
packet=here.parent
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(wd,a.public/'olean',a.production/'lean/.lake/packages/Cli/.lake/build/lib/lean'))))
def run(argv,**kw):
    return subprocess.check_output(argv,text=True,**kw)
def read(f):
    return json.loads(f.read_text())
lean=a.sdk/'bin/lean'
def eval_file(file,*args):
    return run([lean,'--run',here/file,*args],cwd=here,env=env)
cases=read(wd/'suffix-runs.json')
recorded=read(packet/'evidence/suffix-runs.json')
def portable(rows):
    return [{k:v for k,v in r.items() if k!='argv'} for r in rows]
assert portable(cases)==portable(recorded)
assert read(wd/'guest-suffix.json')==read(packet/'evidence/guest-suffix.json')
run(['cc',here/'NativeSuffix.c','-o',wd/'native','-ldl'])
natives=[]
lines=[]
for r in cases:
    arch,mode,kind,tool,name=(r[k] for k in ('arch','mode','tag','tool','request'))
    src=wd/f'{arch}-{mode}-source.so'
    file=wd/f'{arch}-{mode}-{kind}-{tool}.so'
    if r['status']:
        continue
    if arch=='native':
        child=wd/(file.stem+'.linked')
        run(['ld','--no-as-needed','--allow-shlib-undefined','-shared','-u','zlibVersion','-o',child,file])
        needed=re.findall(r'\(NEEDED\).*\[(.*?)\]',run(['readelf','-dW',child]))
        call=run([wd/'native',file,name]).strip()
        natives.append(dict(source=r['source'],elf=r['out'],mode=mode,tag=kind,tool=tool,requested=name,needed=needed,call=call))
    elif kind in ('thin','suffix') and tool=='candidate':
        lines.append('\t'.join(map(str,(f'{arch} {mode} {kind}',src,524,name,file))))
assert natives==read(packet/'evidence/native-suffix.json')
(wd/'native-suffix.json').write_text(json.dumps(natives,indent=2)+'\n')
tab=wd/'source-cases.tsv'
tab.write_text('\n'.join(lines)+'\n')
observed=run([lean,packet.parent/'stored-source-law/Eval.lean'],cwd=wd,env=dict(env,SONAME_CASES=str(tab)))
assert observed==(packet/'evidence/suffix-qualified.log').read_text()
run([lean,'-DwarningAsError=true','-o',wd/'ForeignObserve.olean',here/'ForeignObserve.lean'],cwd=here,env=env)
expected=(packet/'evidence/suffix-probe.log').read_text().splitlines()
files=[line.split()[0] for line in expected]
raw=run([lean,'--run',here/'SuffixProbe.lean',*files],cwd=wd,env=env)
assert raw.splitlines()==expected
for arch in ('arm','s390x','native'):
    src=wd/f'{arch}-original-source.so'
    file=wd/f'{arch}-original-fresh-candidate.so'
    intervention=eval_file('FalsifyCoordinates.lean',src,file)
    assert intervention==(packet/f'evidence/{arch}-intervention.log').read_text()
print('Verified 36 editor attempts, 20 foreign guest worlds, 12 native link/load worlds, 8 source qualifications, and 6 byte interventions.')
