"""Native AArch64 fixture demonstrating different uses of r_info in glibc."""
import argparse,hashlib,json,os,platform,resource,signal,struct,subprocess,tempfile
from pathlib import Path
from records import records,with_ordinal,dynamic
p=argparse.ArgumentParser();p.add_argument('--out',required=True,type=Path);args=p.parse_args()
assert platform.machine()=='aarch64'
w=Path(tempfile.mkdtemp(prefix='native rel roles ',dir=args.out.resolve()))
(w/'provider.c').write_text('int chosen(void){return 7;} int other(void){return 13;}\n')
(w/'main.c').write_text('extern int chosen(void),other(void); int (*volatile keep)(void)=other; static int x=1; static int *volatile relative=&x; int main(void){return chosen()+*relative;}\n')
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR')}
def build(args): subprocess.run(['cc',*args],cwd=w,env=env,check=True)
build(['-fPIC','-shared','-Wl,-soname,libfixture.so','provider.c','-o','libfixture.so'])
build(['-fPIE','-pie','-Wl,-z,now,-rpath,$ORIGIN','main.c','-L.','-lfixture','-o','original'])
b=(w/'original').read_bytes();main,plt=records(b)
relative=main[0];assert relative['code']==1027 and relative['ordinal']==0 and dynamic(b)[0][0x6ffffff9][0]>0
call,=[r for r in plt if r['name'][1]==b'chosen'.hex()]
other,={r['ordinal'] for r in main+plt if r['name'][1]==b'other'.hex()}
tests=[('original',b,8),('relative',with_ordinal(b,relative,other),8),('jump',with_ordinal(b,call,other),14),
       ('relative-unmapped',with_ordinal(b,relative,0xfffffffe),8)]
# Outside the counted prefix glibc consumes version metadata before the machine operation.
ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
dy,=[r for i in range(n) if (r:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==2]
count,=[p for p in range(dy[2],dy[2]+dy[5],16) if struct.unpack_from('<Q',b,p)[0]==0x6ffffff9]
assert 0x6ffffff0 in dynamic(b)[0]
for n,ordinal,code in [('uncounted-original',0,8),('uncounted-other',other,8),('uncounted-unmapped',0xfffffffe,-signal.SIGSEGV)]:
    data=bytearray(with_ordinal(b,relative,ordinal));struct.pack_into('<Q',data,count+8,0)
    tests.append((n,bytes(data),code))
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
report={}
for n,data,expected in tests:
    f=w/n
    if n!='original':f.write_bytes(data);f.chmod(0o755)
    r=subprocess.run([f],cwd=w,env=env,timeout=10,capture_output=True,preexec_fn=no_core)
    assert r.returncode==expected,(n,r.returncode)
    report[n]=dict(expected_exit=expected,exit=r.returncode,sha256=hashlib.sha256(data).hexdigest())
report.update(machine=platform.machine(),libc=platform.libc_ver(),relative_row=relative,jump_row=call,other_ordinal=other,original_relacount=dynamic(b)[0][0x6ffffff9][0],versym=dynamic(b)[0][0x6ffffff0][0])
(w/'native.json').write_text(json.dumps(report,indent=2)+'\n');print(w)
