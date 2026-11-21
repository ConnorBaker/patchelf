"""Replay only the source admission and its verified product imports."""
import argparse, graphlib, gzip, hashlib, json, os, shutil, struct, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('repo','upstream','sdk-bin'):p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--parent',type=Path,help='Optional matching product module prefix; otherwise rebuild the 23 lower modules')
a=p.parse_args()
e=Path(__file__).resolve().parent
packet=json.loads((e/'bound.json').read_text())
def git(repo,ref):return subprocess.check_output(['git','-C',repo.resolve(),'show',ref])
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
authority='11818edcc76855af4f7f72be2ea5397d572b8d7f:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/bindings.json.gz'
allrows=json.loads(gzip.decompress(git(a.repo,authority)))
base={k:allrows[k] for k in packet['roots']}
data=base|packet['extra']
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    env={**os.environ,'LEAN_PATH':str(w),'PATH':str(a.sdk_bin.resolve())+':'+os.environ['PATH'],'PREFIX_DIR':str(w),'PREFIX_INPUT':str(w/'source.elf')}
    def run(*cmd):return subprocess.check_output(cmd,env=env,cwd=w,text=True).splitlines()
    for n in graphlib.TopologicalSorter({k:x['direct'].keys() for k,x in data.items()}).static_order():
        r=data[n];stem=Path(*n.split('.'));s=stem.with_suffix('.lean');obj=stem.with_suffix('.olean')
        (w/s).parent.mkdir(parents=True,exist_ok=True)
        if n in base:(w/s).write_bytes(git(a.repo,'0834265e405e6e8a8ccaab78c8fdb642c58a1a6c:lean/'+str(s)))
        else:shutil.copyfile((e.parent if n=='Gap' else e)/s,w/s)
        assert sha(w/s)==r['source'],n
        if n in base and a.parent:
            for ext in {'.olean',*r['facets']}:shutil.copyfile(a.parent/stem.with_suffix(ext),w/stem.with_suffix(ext))
        else:run('lean','-s','131072','-DwarningAsError=true','-o',obj,s)
        assert sha(w/obj)==r['artifact'],n
        for ext,h in r.get('facets',{}).items():assert sha(w/stem.with_suffix(ext))==h,(n,ext)
        deps={'.'.join(f.relative_to(w).with_suffix('').parts):sha(f) for f in map(Path,run('lean','--deps',s)) if f.is_relative_to(w)}
        assert deps==r['direct'],(n,deps)
    run('leanchecker','Instance')
    b=git(a.upstream,'2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386');(w/'source.elf').write_bytes(b)
    h=bytearray(b);shoff=struct.unpack_from('<I',b,32)[0];stride,count=struct.unpack_from('<HH',b,46)
    (tab,)=[struct.unpack_from('<10I',b,shoff+i*stride) for i in range(count) if struct.unpack_from('<I',b,shoff+i*stride+4)[0]==2]
    pos=tab[4]+7*tab[9]+4
    val=struct.unpack_from('<I',b,pos)[0];assert (pos,val)==(5664,134513188)
    struct.pack_into('<I',h,pos,val+1);(w/'symbol.elf').write_bytes(h)
    for k,v in packet['inputs'].items():assert sha(w/k)==v
    for k in ('cases','test'):
        assert run('lean','-DwarningAsError=true',e/(k.capitalize()+'.lean'))==packet[k],k
    print('Verified original-source interval, positive source preparation, all 32 bindings and both original-file controls')
