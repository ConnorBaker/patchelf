"""Reproduce the previously linked i386 fixture templates; no guest execution."""
import argparse,os,subprocess,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('as','ld','host-libs','out'):p.add_argument('--'+k,type=Path,required=True)
a=vars(p.parse_args());out=a['out'].resolve();out.mkdir(parents=True,exist_ok=False);here=Path(__file__).resolve().parent;env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR') if k in os.environ};plain=dict(env);env['LD_LIBRARY_PATH']=str(a['host_libs'].resolve());records=[]
def run(args,tool=True):
 q=subprocess.run(args,cwd=out,env=env if tool else plain,capture_output=True,timeout=20);records.append(dict(argv=list(map(str,args)),exit=q.returncode,stdout_hex=q.stdout.hex(),stderr_hex=q.stderr.hex()));(out/'commands.json').write_text(json.dumps(records,indent=2)+'\n');assert q.returncode==0
run([str(a['as'].resolve()),'-o','robust.o',str(here/'callback.s')])
for label,extra in [('base',[]),('spare',['--soname','axx/bbb'])]:
 run([str(a['ld'].resolve()),'-pie','--dynamic-linker','/lib/ld-linux.so.2','-rpath','xx/aaa',*extra,'--build-id=none','--section-start=.funcA=0x616161','--section-start=.funcB=0x626262','-o',label,'robust.o'])
 run(['python3',str(here/'template.py'),str(out/label)],tool=False)
expected={'base-alias':'500d50e4498151a4a746fd76cfb7f5d3e7ccaf2b88982604628c25e8478247ad','base-disjoint':'cb6becd37b60de37d4e6210882f304381b9d8f4c89d61ad381fc97b517180cae','spare-alias':'283e0463b0bade54117239f31be3ef608e82328ec1a6be524051f38269e2159f'}
actual={n:hashlib.sha256((out/n).read_bytes()).hexdigest() for n in expected};(out/'fixture-pins.json').write_text(json.dumps(actual,indent=2)+'\n');assert actual==expected;print(json.dumps(actual))
