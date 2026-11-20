"""Qualify original file bytes before comparison to the actual editor's result."""
import argparse,os,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['editor','qualifiers','product','lean','out','packages','guest','clientarm','client390']:
    p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args();a.out.mkdir();script=Path(__file__).parent/'QualifyCompound.lean'
env=os.environ|{'LEAN_PATH':str(a.qualifiers)+':'+str(a.product/'.lake/packages/Cli/.lake/build/lib/lean')}
path='$ORIGIN/providers';lib='libnix-probe.so';body=a.out/'body';body.write_bytes((path+'\0'+lib).encode())
def run(args,ok=True):
    r=subprocess.run(args,capture_output=True,env=env,timeout=100)
    if ok:assert r.returncode==0,(args,r.stdout,r.stderr)
    return r
def sha(b):return hashlib.sha256(b).hexdigest()
records=[]
for arch,triple,loader,client in [('armhf','arm-linux-gnueabihf','ld-linux-armhf.so.3',a.clientarm),('s390x','s390x-linux-gnu','ld64.so.1',a.client390)]:
    d=a.out/arch;d.mkdir();src=d/'source';dest=d/'libz.so.1'
    base=a.packages/arch/'usr/lib'/triple/'libz.so.1.3.1';g=a.guest/arch/'usr/lib'/triple
    run([a.editor,'--force-rpath','--set-rpath','@'+str(body),'--output',src,base]);old=src.read_bytes()
    run([a.editor,'--force-rpath','--set-rpath',path,'--add-needed',lib,'--output',dest,src])
    info=run([a.lean,'--run',script,src,path,lib,dest]).stdout.decode().strip()
    miss=run([a.lean,'--run',script,src,path+'x',lib,dest],False);assert miss.returncode!=0
    providers=d/'providers';providers.mkdir();alias=providers/lib;alias.symlink_to(g/'libm.so.6')
    guest=[a.guest/'usr/bin'/('qemu-'+('arm' if arch=='armhf' else 's390x')+'-static'),
           g/loader,'--inhibit-cache','--library-path',str(d)+':'+str(g),client]
    if arch=='armhf':guest.extend([dest,'libz.so.1'])
    yes=run(guest);alias.unlink();no=run(guest,False);assert no.returncode!=0
    assert old==src.read_bytes()
    records.append(dict(arch=arch,original=sha(old),published=sha(dest.read_bytes()),qualified=info,
                        wrong_request_diagnostic=miss.stderr.decode().strip(),guest=yes.returncode,withheld=no.returncode))
(a.out/'report.json').write_text(json.dumps(records,indent=2)+'\n')
