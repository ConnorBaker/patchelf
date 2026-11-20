"""Compile and run the private checked comparator; never rebuild the product."""
import argparse, hashlib, json, os, shutil, struct, subprocess
from pathlib import Path
HERE = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for name in ['sources', 'out', 'lean', 'lean-path', 'cc', 'editor']:
    p.add_argument('--'+name, required=True)
a = p.parse_args()
W = Path(a.out).resolve(); W.mkdir()
S = Path(a.sources).resolve(); E = Path(a.editor).resolve()
env = dict(PATH=os.defpath, LC_ALL='C', LEAN_PATH=str(W)+':'+a.lean_path)
sha = lambda f: hashlib.sha256(Path(f).read_bytes()).hexdigest()
expected = json.loads((HERE/'expected.json').read_text())
commands = []
def run(args):
    r = subprocess.run(list(map(str,args)), cwd=W, env=env, capture_output=True, timeout=90)
    v = dict(argv=list(map(str,args)), exit=r.returncode,
             stdout=r.stdout.decode(errors='replace'), stderr=r.stderr.decode(errors='replace'))
    (W/f'command-{len(commands):03}.json').write_text(json.dumps(v,indent=2)+'\n')
    commands.append(v)
    return v

def checked(args):
    r = run(args); assert r['exit']==0, r
    assert 'warning:' not in r['stdout']+r['stderr'], r
    return r

for n in ['OpaqueElection.lean','Main.lean','Audit.lean']: shutil.copyfile(HERE/n,W/n)
checked([a.lean,'-o',W/'OpaqueElection.olean',W/'OpaqueElection.lean'])
checked([a.lean,'-o',W/'Main.olean',W/'Main.lean'])
audit = checked([a.lean,W/'Audit.lean'])
for name in ['observe','payload']:
    checked([a.cc,'-Wall','-Wextra','-Werror',HERE.parent/(name+'.c'),'-ldl','-o',W/name])
report = dict(cases=[], profiles=[], audit=audit, commands=commands)
def trial(src,label):
    before=sha(src); out=W/(label+'.out.so')
    rec=dict(sourceSha=before, sourceNative=checked([W/'observe',src]),
             sourceOpaque=checked([W/'payload',src]), command=run([a.lean,'--run',W/'Main.lean',src,out]))
    if out.exists():
        rec.update(targetSha=sha(out), native=checked([W/'observe',out]),
                   opaque=checked([W/'payload',out]), size=out.stat().st_size,
                   changedBytes=sum(x!=y for x,y in zip(src.read_bytes(),out.read_bytes())))
        repeat=W/(label+'.repeat.so')
        rec['repeat']=checked([E,'--remove-rpath','--output',repeat,out])
        rec['repeatByteExact']=repeat.read_bytes()==out.read_bytes()
        rec['printed']=checked([E,'--print-rpath',out])
    assert sha(src)==before
    return rec

for name,pins in expected['originals'].items():
    source=S/name; assert sha(source)==pins['sourceSha']
    copied=W/name; shutil.copyfile(source,copied)
    result=trial(copied,name)
    assert result['command']['exit']==0 and result['targetSha']==pins['targetSha']
    assert result['repeatByteExact'] and result['printed']['stdout']=='\n'
    assert result['native']['stdout'].strip().split()[:3]==result['sourceNative']['stdout'].strip().split()[:3]
    assert result['native']['stdout'].strip().endswith(' 0')
    assert result['opaque']['stdout'].strip()=='130936 29 4'
    report['cases'].append(dict(name=name,**result))
base=(W/'match-stripped.guarded.so').read_bytes()
ph=struct.unpack_from('<Q',base,32)[0]; step,count=struct.unpack_from('<HH',base,54)
slot=next(ph+i*step for i in range(count) if struct.unpack_from('<I',base,ph+i*step)[0]==0x60000042)
for name,field,value in [('alignment4096',48,4096),
                         ('other-vaddr',16,struct.unpack_from('<Q',base,slot+16)[0]+1),
                         ('other-paddr',24,struct.unpack_from('<Q',base,slot+24)[0]+1)]:
    data=bytearray(base); old=struct.unpack_from('<Q',data,slot+field)[0]
    struct.pack_into('<Q',data,slot+field,value)
    source=W/(name+'.source.so');source.write_bytes(data)
    result=trial(source,name)
    assert result['sourceSha']==expected['profiles'][name]['sourceSha']
    if name=='alignment4096':assert result['command']['exit']==0 and result['targetSha']==expected['profiles'][name]['targetSha']
    else:assert result['command']['exit']==1 and 'opaque coordinate profile differs' in result['command']['stderr'] and 'targetSha' not in result
    report['profiles'].append(dict(name=name,fieldOffset=slot+field,old=old,new=value,**result))
report['sources']={n:sha(HERE/n) for n in ['OpaqueElection.lean','Main.lean','Audit.lean','replay.py']}
report['sharedSources']={n:sha(HERE.parent/n) for n in ['observe.c','payload.c','replay.py','client.s']}
report['tools']={n:dict(sha=sha(v),version=run([v,'--version'])) for n,v in [('lean',a.lean),('cc',a.cc),('editor',a.editor)]}
text=json.dumps(report,indent=2)+'\n'
for old,new in sorted([(str(W),'WORK'),(str(S),'INPUTS'),(str(HERE),'PACKAGE'),(str(HERE.parent),'SHARED'),(a.lean_path,'LEAN_PATH'),
                       (str(Path(a.lean).resolve()),'LEAN'),(str(Path(a.cc).resolve()),'CC'),(str(E),'EDITOR')],key=lambda x:len(x[0]),reverse=True):text=text.replace(old,new)
(W/'report.json').write_text(text)
print(json.dumps(dict(result='PASS',originals=4,profiles=3,reportSha=hashlib.sha256(text.encode()).hexdigest())))
