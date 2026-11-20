"""Use the selected production operations and inspect the emitted bytes with their reader and native loader."""
import argparse,hashlib,json,os,re,resource,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ('lean','cases','out','decoys','provider'):
    p.add_argument('--'+key,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir(); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
sha=lambda b:hashlib.sha256(b).hexdigest()
orig=a.provider.read_bytes();assert sha(orig)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
folder=a.out/'GLIBCXX_3.4.32';folder.mkdir();(folder/'libapt-private.so.0.0').write_bytes(orig.replace(b'2.8.4\x00',b'9.7.6\x00'))
root=Path(__file__).parent
def lean(module,*args):
    r=subprocess.run([a.lean,'--run',root/module,*args],text=True,capture_output=True,timeout=180,check=True)
    return [line.split('\t') for line in r.stdout.splitlines()]
files=sorted(a.cases.glob('*/source')); rows={}
for case,prep,s,m in lean('Writer.lean',a.out,*files):
    row={'prepare':prep,'set':{'operation':s},'remove':{'operation':m}};rows[case]=row
    for label in ('set','remove'):
        f=a.out/case/label;out=row[label]
        if out['operation']!='ok':
            assert not f.exists(); continue
        files.append(f); b=f.read_bytes();f.chmod(0o755)
        run=subprocess.run([f,'--version'],cwd=a.out,env={'PATH':os.defpath,'LC_ALL':'C','LD_DEBUG':'libs'},text=True,capture_output=True,timeout=30)
        out.update(sha=sha(b),native=[run.returncode,run.stdout.strip(),re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',run.stderr,re.M)])
ref=a.decoys/'decoy-1541/output'
for module,key in [('Probe.lean','registeredLinkedRuntime'),('RoleNames.lean','symbolRoles')]:
    for f,*values in lean(module,ref,*files):
        path=Path(f);rows[path.parent.name].setdefault(path.name,{})[key]=values
(a.out/'pure.json').write_text(json.dumps(rows,indent=2)+'\n')
