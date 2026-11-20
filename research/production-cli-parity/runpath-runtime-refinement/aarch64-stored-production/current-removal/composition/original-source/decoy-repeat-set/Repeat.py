"""Run one normal editor twice on the exact same request. Reopen both files in glibc."""
import argparse,hashlib,json,os,re,subprocess,shutil,struct
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('decoys','baseline','apt','provider','out','cli','lean'):
    p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir(); text='GLIBCXX_3.4.32'
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(a.provider)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
assert sha(a.apt)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
assert sha(a.baseline).startswith('c50dec14')
(a.out/text).mkdir();(a.out/text/'libapt-private.so.0.0').write_bytes(a.provider.read_bytes().replace(b'2.8.4\0',b'9.7.6\0'))
def run(cmd,**kw):
    r=subprocess.run(cmd,capture_output=True,text=True,timeout=60,**kw)
    return [r.returncode,r.stdout.strip(),r.stderr.strip()]
results={};files=[]
for label,original in [('1540',a.decoys/'decoy-1540/input'),('1541',a.decoys/'decoy-1541/input'),('baseline',a.baseline),('package',a.apt)]:
    case=a.out/label;case.mkdir();src=case/'original';shutil.copyfile(original,src);src.chmod(0o755)
    originalHash=sha(original);result={}
    for name in ['original','first','second']:
        dest=case/name; row={}
        if name!='original':
            dest.write_bytes(b'unchanged')
            row['command']=run([a.cli,'--set-rpath',text,'--output',dest,src])
            if row['command'][0]:
                assert dest.read_bytes()==b'unchanged';result[name]=row;break
        dest.chmod(0o755); files.append(dest)
        code,msg,trace=run([dest,'--version'],cwd=a.out,env={'PATH':os.defpath,'LC_ALL':'C','LD_DEBUG':'libs'})
        row.update(sha=sha(dest),native=[code,msg,re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',trace,re.M)],
                   printed=run([a.cli,'--print-rpath',dest]))
        row['readelf']=[l.strip() for l in run(['readelf','-dW',dest])[1].splitlines() if '(RUNPATH)' in l or '(STRSZ)' in l]
        result[name]=row;src=dest
    assert sha(original)==originalHash==sha(case/'original')
    results[label]=result
for script,key in [('Probe','registeredLinkedRuntime'),('RoleNames','symbolRoles')]:
    returned=run([a.lean,'--run',Path(__file__).with_name(script+'.lean'),a.decoys/'decoy-1541/output',*files])
    assert not returned[0],returned
    for line in returned[1].splitlines():
        f,*cols=line.split('\t'); f=Path(f); results[f.parent.name][f.name][key]=cols
(a.out/'repeat.json').write_text(json.dumps(dict(cli=sha(a.cli),provider=sha(a.provider),rows=results),indent=2)+'\n')
for k,r in results.items():print(k,[(n,x.get('native',x.get('command'))[:2]) for n,x in r.items()])
