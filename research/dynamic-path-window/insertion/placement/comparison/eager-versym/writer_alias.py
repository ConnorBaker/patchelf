"""Compare a real version-cell alias on both existing RUNPATH placements."""
import argparse,ast,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'relocation-choice-independent'))
from records import dynamic
p=argparse.ArgumentParser()
for n in ('lake','mathlib','imports','relocation','out'):p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();out=Path(tempfile.mkdtemp(prefix='apt vs version reads ',dir=a.out))
b=bytearray(Path('/usr/bin/apt').read_bytes());sha=lambda data:hashlib.sha256(data).hexdigest()
assert sha(b)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
t,off=dynamic(b);base=t[5][0]+1690-2*3
assert base%2==0
ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
dy,=[r for i in range(n) if (r:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==2]
q,=[i for i in range(dy[2],dy[2]+dy[5],16) if struct.unpack_from('<Q',b,i)[0]==0x6ffffff0]
original=t[0x6ffffff0][0];struct.pack_into('<Q',b,q+8,base);(out/'source').write_bytes(b)
env={k:v for k,v in os.environ.items() if k in ('HOME','PATH','LANG','LC_ALL','TMPDIR')};env['LEAN_PATH']=str(a.imports)
env['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=env,text=True).strip()
def call(mod,*args):
    r=subprocess.run([a.lake.with_name('lean'),'--run',mod,*args],cwd=out,env=env,capture_output=True,text=True,check=True)
    return r.stdout.strip()
def read(file):return ast.literal_eval(call(here/'EagerVersymMain.lean',file))
src=read('source')
report=dict(source_input=sha(b),old_versym=original,versym=base,changed_dynamic_word=q+8,ordinal3_source=src[1][0],cases=[])
for name,text in [('fresh','$ORIGIN/lib'),('stored','libc.so.6')]:
    branch=call(a.relocation/'RelocationChoiceMain.lean','source',name,text);assert branch.endswith('.'+name)
    dst=read(name);assert (dst==src)==(name=='stored')
    report['cases'].append(dict(branch=name,text=text,target=sha((out/name).read_bytes()),all_version_reads_equal=dst==src,ordinal3_target=dst[1][0]))
(out/'alias.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'alias.json')
