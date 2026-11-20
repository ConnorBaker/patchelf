"""A paired observation can preserve an existing disagreement."""
import argparse,ast,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
from replay import reference,split
parser=argparse.ArgumentParser()
for key in ['lake','mathlib','imports','out']:
    parser.add_argument('--'+key,required=True,type=Path)
args=parser.parse_args();args.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(dir=args.out)).resolve()
source=work/'divergent input';target=work/'divergent output'
data=Path('/usr/bin/apt').read_bytes()
assert hashlib.sha256(data).hexdigest()=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
wire=bytearray(split(data))
_,fields,base,_=reference(wire)
index,=struct.unpack_from('<I',wire,fields['aux'])
assert wire[base+index:base+index+11]==b'GLIBC_2.34\0'
wire[base+index+9]=ord('5')
source.write_bytes(wire)
def lean(name,*a):
    env={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ}
    env['LEAN_PATH']=str(args.imports.resolve())
    return subprocess.run([args.lake.resolve(),'env','lean','--run',Path(__file__).resolve().parent/(name+'.lean'),*a],
        cwd=args.mathlib,env=env,text=True,capture_output=True,check=True).stdout.strip()
before=ast.literal_eval(lean('NeedProfileMain','read',source))
diff=[(bytes(i[0]).decode(),bytes(j[0]).decode()) for a,b in zip(*before) for i,j in zip(a[2],b[2]) if i!=j]
assert diff==[('GLIBC_2.34','GLIBC_2.35')]
ready=lean('PackageVersionMain','ready','fresh',source,'$ORIGIN/lib')
selected=lean('PackageVersionMain','set',source,target,'$ORIGIN/lib')
same=lean('PackageVersionMain','compare',source,target)
assert ready=='source Ready' and selected.endswith('.fresh') and same=='true' and source.read_bytes()==wire
assert ast.literal_eval(lean('NeedProfileMain','read',target))==before
print(json.dumps(dict(source=hashlib.sha256(wire).hexdigest(),target=hashlib.sha256(target.read_bytes()).hexdigest(),
    disagreement=diff,source_ready=ready,selection=selected,paired_meaning_equal=True),indent=2))
