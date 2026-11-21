"""Replay the frozen normal-native checks; --build requests one fresh normal Lake build."""
import argparse,hashlib,json,os,shutil,subprocess,sys,tarfile,gzip
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['repo','stage','sdk','cli']:p.add_argument('--'+n,required=True,type=Path)
p.add_argument('--standalone-regression',action='store_true');p.add_argument('--build',action='store_true');a=p.parse_args();H=Path(__file__).resolve().parent;R=a.repo.resolve();D=a.stage.resolve();D.mkdir();rev='42bfde9a0ee214e415107ce7b4c00a8011b51130';cache=Path.home()/'.cache/patchelf-research';kit=cache/'retired-experiments/suite-native-parents-20261120'
def run(args,**kw):subprocess.run(list(map(str,args)),check=True,**kw)
def restore(digest,dest):
 with dest.open('wb')as f:run(['zstd','-qdc',cache/'verified-native'/digest/'patchelf.zst'],stdout=f)
 assert hashlib.sha256(dest.read_bytes()).hexdigest()==digest;dest.chmod(0o555)
for n in ['build.sh','fixtures.sh','suite156.py','bind.py','typed-deps.py','comparison.py','located-inputs.py','located-native-current.py','retention-inputs.py','retention-inputs.tar.gz','retention-native.py','retention-check.py','retention-guests.py','retention-copy.json','check-eff.py','provider-native.py','provider-expected.json.gz','controls-as-published.py','standalone-native.py','standalone-inputs.tar.gz']:shutil.copyfile(H/n,D/n)
for sub in ['parent','packet','nodeflib','provider','terminal-cache']:shutil.copytree(H/sub,D/sub)
restore('da9371eb6c5d0385f281b9db1b96b9513dd03b576bb307c425f01a24b89a5fdc',D/'previous')
if a.build:
 with (D/'build.log').open('wb')as f:run(['sh',D/'build.sh',R,D,a.sdk,a.cli,rev],stdout=f,stderr=subprocess.STDOUT)
 shutil.copyfile(D/'product/lean/.lake/build/bin/patchelf',D/'native');(D/'native').chmod(0o555)
 assert hashlib.sha256((D/'native').read_bytes()).hexdigest()=='26c28a9e1a51f67d73a6482b27a9abeb97f2213ec98e6c8b9d7e3dd3a957052e'
 run([sys.executable,D/'bind.py',D,R,rev]);run([sys.executable,D/'typed-deps.py',a.sdk]);run([sys.executable,D/'comparison.py'])
else:
 restore('26c28a9e1a51f67d73a6482b27a9abeb97f2213ec98e6c8b9d7e3dd3a957052e',D/'native')
 dest=D/'product/lean/.lake/build/bin';dest.mkdir(parents=True);shutil.copyfile(D/'native',dest/'patchelf');(dest/'patchelf').chmod(0o555)
for q in ['/tmp/patchelf-c6-suite-yIs0vx3G','/tmp/patchelf-production-suite-mo5suxcq']:assert not Path(q).exists(),q
run(['sh',D/'fixtures.sh',D,R]);run(['git','-C',R,'archive','1c2eaaed891d903c2e49abc16f7f3070f6d2b3c1' if a.standalone_regression else rev,'lean/tests','tests'],stdout=(D/'test-tree.tar').open('wb'));run(['tar','xf',D/'test-tree.tar','-C',D/'local'])
run([sys.executable,kit/'recover.py',D/'guestkit','usr/bin/qemu-i386-static','cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2'])
if a.standalone_regression:
 f=D/'parent/reference156.json.gz';b=json.load(gzip.open(f));n='69-cli-pathless-replace-needed';b['local'][n]='PASS';b['localScripts'][n+'.sh']=hashlib.sha256((D/'local/lean/tests/cases'/(n+'.sh')).read_bytes()).hexdigest();f.write_bytes(gzip.compress(json.dumps(b).encode(),mtime=0))
with tarfile.open(D/'standalone-inputs.tar.gz')as t:t.extractall(D/'standalone',filter='data')
run([sys.executable,D/'standalone-native.py'])
run([sys.executable,D/'suite156.py',D,R,rev]);run([sys.executable,D/'located-inputs.py',R,D]);run([sys.executable,D/'retention-inputs.py',D]);run([sys.executable,D/'located-native-current.py']);run([sys.executable,D/'retention-native.py']);run([sys.executable,D/'retention-check.py',D]);run([sys.executable,D/'retention-guests.py'])
ref=kit/'linked-inputs/direct/reference-patchelf';q=D/'guestkit/usr/bin/qemu-i386-static';ld=D/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2'
run([sys.executable,D/'packet/mixed.py','--repo',R,'--candidate',D/'native','--previous',D/'previous','--upstream',ref,'--qemu',q,'--loader',ld,'--report',D/'mixed.json','--emit-inputs',D/'inputs']);run([sys.executable,D/'packet/relocate.py',D]);run([sys.executable,D/'check-eff.py',D]);run([sys.executable,D/'provider-native.py',R])
(D/'provider/fixtures.tar.gz').write_bytes(subprocess.check_output(['git','-C',R,'show','6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/fixtures.tar.gz']))
g=D/'provider/guest';(g/'sysroot/lib').mkdir(parents=True);shutil.copyfile(ld,g/'sysroot/lib/ld-linux.so.2')
run([sys.executable,g/'replay.py','--candidate',D/'native','--selected',D/'previous','--upstream',ref,'--qemu',q,'--sysroot',g/'sysroot'])
N=D/'nodeflib';(N/'cases').mkdir();run([sys.executable,N/'Inputs.py',N/'cases'],cwd=R);run([sys.executable,N/'commands.py',N],cwd=R,env=dict(os.environ,PROOF_SDK=str(a.sdk/'bin')))
print('PASS; caller owns stage and the two explicit /tmp fixture roots until reviewed and removed.')
