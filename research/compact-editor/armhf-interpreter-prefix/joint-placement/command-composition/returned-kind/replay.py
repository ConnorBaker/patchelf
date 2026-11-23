"""Rebuild both the type-returning editor and the complete public-command comparison."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
base = runpy.run_path(str(PARENT/'replay.py'))
source = base['source']
modules = json.loads((PARENT/'bindings.json').read_text())['imports']
def digest(b):
    return sha256(b).hexdigest()

def migration(old, new):
    def body(text):
        return text.split('private def change ',1)[1].split('\ndef main ',1)[0]
    previous = 'private def previousChange ' + body(old)
    file_main = 'private def previousMain ' + old.split('\ndef main ',1)[1]
    file_main = file_main.replace('out ← change src c','out ← previousChange src c')
    start, end = '  if c.printInterpreter', '  let mut b := header'
    common = start + body(new).split(start,1)[1].split(end,1)[0]
    tail = end + body(new).split(end,1)[1]
    before = 'private def withHeader (src : ByteArray) (c : Command) (f : ByteArray → IO ByteArray) : IO ByteArray := do\n'
    after = 'private def tail (header : ByteArray) (c : Command) (dyn : Bool) : IO ByteArray := do\n'
    return previous+file_main+before+common+'  f header\n\n'+after+tail+(HERE/'Migration.suffix').read_text()

def prepared(work):
    counts = {}
    for path in modules:
        dst = work/(path+'.lean')
        dst.parent.mkdir(parents=True,exist_ok=True)
        data = source('editor/'+path+'.lean')
        assert digest(data)==modules[path]['source']
        dst.write_bytes(data)
    counts['previous_product'] = sum(len((work/(n+'.lean')).read_text().splitlines()) for n in modules)
    original = (work/'Main.lean').read_text()
    header = (work/'Editor/Header.lean').read_text()
    subprocess.run(['patch','--fuzz=0','-s','-p1','-i',HERE/'product.patch'],cwd=work,check=True)
    new = (work/'Main.lean').read_text()
    counts['candidate_product'] = sum(len((work/(n+'.lean')).read_text().splitlines()) for n in modules)
    normal = {n:digest((work/(n+'.lean')).read_bytes()) for n in modules}
    shared = (PARENT/'Command.suffix').read_text()
    old = '  IO.ofExcept (Header.check src)\n  let _ ← IO.ofExcept (Header.word src 16 2 (src[5]! == 2))'
    assert shared.count(old)==1
    simple = shared.replace(old,'  let _ ← IO.ofExcept (Header.checkKind src)')
    digit = (PARENT/'Digits4096.lean').read_text()
    counts['previous_matched'] = counts['previous_product'] + 1 + len((digit+shared).splitlines())
    counts['candidate_matched'] = counts['candidate_product'] + 1 + len((digit+simple).splitlines())
    bridge = (HERE/'Header.suffix').read_text()
    check0 = 'def check '+header.split('def check ',1)[1].split('\ndef osAbi ',1)[0]
    assert ('private '+check0.replace('def check ','def previousCheck ',1)) in bridge
    extra = migration(original,new)
    (work/'Editor/Header.lean').open('a').write(bridge)
    (work/'Main.lean').write_text('import Digits4096\n'+new+extra+simple)
    (work/'Digits4096.lean').write_text(digit)
    counts['coupled_migration'] = sum(len((work/(n+'.lean')).read_text().splitlines()) for n in [*modules,'Digits4096'])
    return normal,counts

def verify(sdk,work):
    normal,counts = prepared(work)
    env = dict(os.environ,LEAN_PATH=str(work),PATH=f"{sdk}:{os.environ['PATH']}")
    def call(args):
        return subprocess.check_output(args,cwd=work,env=env,text=True)
    # Every local import resolves in this empty, self-contained source stage.
    graph={}
    for n in [*modules,'Digits4096']:
        imports=re.findall(r'^import (?:all )?(\S+)',(work/(n+'.lean')).read_text(),flags=re.M)
        graph[n]=[i.replace('.','/') for i in imports if i.startswith('Editor.') or i=='Digits4096']
    built=set()
    while todo := set(graph)-built:
        ready=sorted(n for n in todo if set(graph[n])<=built)
        assert ready,graph
        for n in ready:
            print('checking',n,flush=True)
            call([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
        built.update(ready)
    for n in graph:
        deps=call([sdk/'lean','--deps',n+'.lean']).splitlines()
        actual=[str(Path(d).relative_to(work).with_suffix('')) for d in deps if Path(d).is_relative_to(work)]
        assert sorted(actual)==sorted(graph[n]),(n,actual,graph[n])
    call([sdk/'leanchecker','--fresh','Main'])
    audit=call([sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean'])
    controls=runpy.run_path(str(HERE/'controls.py'))['exercise'](sdk,work,env,source,digest)
    fields = {n:{'source':digest((work/(n+'.lean')).read_bytes()),'imports':graph[n],
                  'olean':digest((work/(n+'.olean')).read_bytes())} for n in sorted(graph)}
    return dict(revision=base['REV'],sdk=call([sdk/'lean','--version']).strip(),normal=normal,
                lines=counts,bindings=fields,audit=audit.splitlines(),controls=controls)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
    p.add_argument('--record',type=Path,help='write a separate complete receipt')
    a=p.parse_args()
    with TemporaryDirectory(prefix='returned-elf-type-') as d:
        result=verify(a.sdk.resolve(),Path(d))
    if a.record:
        a.record.write_text(json.dumps(result,indent=2)+'\n')
    else:
        assert result==json.loads((HERE/'result.json').read_text())
    print(json.dumps(result['lines']))
    print('\n'.join(result['audit']))
