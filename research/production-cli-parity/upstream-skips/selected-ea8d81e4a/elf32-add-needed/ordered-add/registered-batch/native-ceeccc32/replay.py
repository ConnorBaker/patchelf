"""Replay the one-build native receipt; --build requests a fresh normal default build."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys,tarfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['repo','stage','sdk','cli']:p.add_argument('--'+n,required=True,type=Path)
p.add_argument('--build',action='store_true');a=p.parse_args();R=a.repo.resolve();D=a.stage.resolve();D.mkdir();H=Path(__file__).resolve().parent;rev='ceeccc32e09d31d8a2d84a4bc87a138b0ee14b94';cache=Path.home()/'.cache/patchelf-research';kit=cache/'retired-experiments/suite-native-parents-20261120'
def run(args,**kw):subprocess.run(list(map(str,args)),check=True,**kw)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def restore(h,dst):
 with dst.open('wb')as f:run(['zstd','-qdc',cache/'verified-native'/h/'patchelf.zst'],stdout=f)
 assert sha(dst)==h;dst.chmod(0o555)
files=['build.sh','fixtures.sh','suite159.py','bind.py','typed-deps.py','comparison.py','located-inputs.py','located-native-current.py','retention-inputs.py','retention-inputs.tar.gz','retention-native.py','retention-check.py','retention-guests.py','retention-copy.json','controls-as-published.py','check-eff.py','provider-native.py','provider-expected.json.gz','standalone-native.py','standalone-inputs.tar.gz','add-native.py','add-inputs.tar.gz','repeat-native.py','repeat-inputs.tar.gz','interaction-native.py','grouped-inputs.tar.gz']
for f in files:shutil.copyfile(H/f,D/f)
for sub in ['parent','packet','nodeflib','provider','terminal-cache']:shutil.copytree(H/sub,D/sub)
shutil.copyfile(D/'parent/local83.json',D/'expanded-local.json')
restore('067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d',D/'previous')
restore('3586be500259750d138cb65fc06783f3bcfd2aac0388629ddbc30025d39acd9d',D/'b192')
new='4bfddbe6f620318f04052fc0426a69881fab98e1e172eae84e767f5148a421ab'
if a.build:
 with(D/'build.log').open('wb')as f:run(['sh',D/'build.sh',R,D,a.sdk,a.cli,rev],stdout=f,stderr=subprocess.STDOUT)
 shutil.copyfile(D/'product/lean/.lake/build/bin/patchelf',D/'native');(D/'native').chmod(0o555);assert sha(D/'native')==new
 run([sys.executable,D/'bind.py',D,R,rev]);run([sys.executable,D/'typed-deps.py',a.sdk]);run([sys.executable,D/'comparison.py'])
else:
 restore(new,D/'native');b=D/'product/lean/.lake/build/bin';b.mkdir(parents=True);shutil.copyfile(D/'native',b/'patchelf');(b/'patchelf').chmod(0o555)
for f in ['/tmp/patchelf-c6-suite-yIs0vx3G','/tmp/patchelf-production-suite-mo5suxcq']:assert not Path(f).exists(),f
run(['sh',D/'fixtures.sh',D,R]);archive=subprocess.check_output(['git','-C',R,'archive',rev,'lean/tests','tests']);(D/'tests.tar').write_bytes(archive);run(['tar','xf',D/'tests.tar','-C',D/'local'])
run([sys.executable,kit/'recover.py',D/'guestkit','usr/bin/qemu-i386-static','cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2','cross-i386/prefix/usr/i686-linux-gnu/lib/libc.so.6'])
for name in ['standalone','add','repeat','grouped']:
 with tarfile.open(D/(name+'-inputs.tar.gz'))as t:t.extractall(D/(name+'-inputs' if name in ['repeat','grouped'] else name),filter='data')
shutil.copytree(D/'guestkit',D/'repeat-inputs/guest')
A=D/'add';(A/'runtime').mkdir();shutil.copyfile(D/'guestkit/usr/bin/qemu-i386-static',A/'qemu');(A/'qemu').chmod(0o755)
for name in ['ld-linux.so.2','libc.so.6']:shutil.copyfile(D/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib'/name,A/'runtime'/name)
for name,want in json.loads((A/'copied.json').read_text()).items():
 if(A/name).is_file():assert sha(A/name)==want,name
run([sys.executable,D/'suite159.py',D,R,rev]);run([sys.executable,D/'add-native.py']);run([sys.executable,D/'repeat-native.py']);run([sys.executable,D/'grouped-inputs/matrix.py','candidate']);run([sys.executable,D/'grouped-inputs/matrix.py','previous']);run([sys.executable,D/'interaction-native.py']);run([sys.executable,D/'located-inputs.py',R,D]);run([sys.executable,D/'retention-inputs.py',D]);run([sys.executable,D/'located-native-current.py']);run([sys.executable,D/'retention-native.py']);run([sys.executable,D/'retention-check.py',D]);run([sys.executable,D/'retention-guests.py'])
ref=kit/'linked-inputs/direct/reference-patchelf';q=D/'guestkit/usr/bin/qemu-i386-static';ld=D/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2'
run([sys.executable,D/'packet/mixed.py','--repo',R,'--candidate',D/'native','--previous',D/'previous','--upstream',ref,'--qemu',q,'--loader',ld,'--report',D/'mixed.json','--emit-inputs',D/'inputs']);run([sys.executable,D/'packet/relocate.py',D]);run([sys.executable,D/'check-eff.py',D]);run([sys.executable,D/'provider-native.py',R]);run([sys.executable,D/'standalone-native.py'])
(D/'provider/fixtures.tar.gz').write_bytes(subprocess.check_output(['git','-C',R,'show','6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/fixtures.tar.gz']));g=D/'provider/guest';(g/'sysroot/lib').mkdir(parents=True);shutil.copyfile(ld,g/'sysroot/lib/ld-linux.so.2');run([sys.executable,g/'replay.py','--candidate',D/'native','--selected',D/'previous','--upstream',ref,'--qemu',q,'--sysroot',g/'sysroot'])
N=D/'nodeflib';(N/'cases').mkdir();run([sys.executable,N/'Inputs.py',N/'cases'],cwd=R);run([sys.executable,N/'commands.py',N],cwd=R,env=dict(os.environ,PROOF_SDK=str(a.sdk/'bin')))
print('PASS. Caller owns stage and the two explicit /tmp fixture roots until review and audited removal.')
