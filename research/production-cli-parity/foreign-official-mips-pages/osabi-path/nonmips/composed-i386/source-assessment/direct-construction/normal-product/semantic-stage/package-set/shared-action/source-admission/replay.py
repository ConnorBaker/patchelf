"""Compare the exact parent, rebuild only the two new leaves, and exercise real Main."""
import argparse, gzip, hashlib, json, os, shutil, struct, subprocess, tempfile
from pathlib import Path
parser=argparse.ArgumentParser()
for key in ('repo','upstream','parent','sdk-bin'):
    parser.add_argument('--'+key,type=Path,required=True)
args=parser.parse_args()
here=Path(__file__).resolve().parent
db=json.loads((here/'evidence.json').read_text())
def git(repo,spec): return subprocess.check_output(['git','-C',repo.resolve(),'show',spec])
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
p=args.parent.resolve()
ledger=json.loads(gzip.decompress(git(args.repo,db['parent']+':research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/bindings.json.gz')))
for name,r in ledger.items():
    f=p.joinpath(*name.split('.'))
    assert sha(f.with_suffix('.lean'))==r['source'] and sha(f.with_suffix('.olean'))==r['artifact'],name
    assert all(sha(f.with_suffix(s))==h for s,h in r['facets'].items()),name
    assert all(ledger[k]['artifact']==v for k,v in r['direct'].items()),name
with tempfile.TemporaryDirectory() as t:
    w=Path(t);env={**os.environ,'LEAN_PATH':str(w)+':'+str(p),'PATH':str(args.sdk_bin.resolve())+':'+os.environ['PATH'],
        'SOURCE_DIRECTORY':str(w),'ADMISSION_SOURCE':str(w/'source.elf'),'FAMILY_DEST':str(w/'written')}
    def run(*a): return subprocess.check_output(a,cwd=w,env=env,text=True).splitlines()
    source=git(args.upstream,'2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386')
    (w/'source.elf').write_bytes(source)
    ph,sh=struct.unpack_from('<II',source,28)
    pe,pn,se,sn=struct.unpack_from('<HHHH',source,42)
    dy,=[ph+i*pe for i in range(pn) if struct.unpack_from('<I',source,ph+i*pe)[0]==2]
    ds,=[sh+i*se for i in range(sn) if struct.unpack_from('<I',source,sh+i*se+4)[0]==6]
    for triple in ((200,200,200),(208,240,200)):
        b=bytearray(source)
        for i,x in zip((dy+16,dy+20,ds+20),triple): struct.pack_into('<I',b,i,x)
        (w/'-'.join(map(str,triple))).write_bytes(b)
    (w/'Initial.lean').write_text('import GroupedConstruction\n#eval _root_.main ["--set-os-abi","Linux","--set-rpath","$ORIGIN/libs","--output","actual-main.elf","source.elf"]\n')
    run('lean','Initial.lean')
    for name,h in db['inputs'].items(): assert sha(w/name)==h,name
    for n,r in db['proofs'].items():
        shutil.copyfile(here/(n+'.lean'),w/(n+'.lean'));assert sha(w/(n+'.lean'))==r['source']
        direct=[Path(x).resolve() for x in run('lean','--deps',n+'.lean') if x.startswith(str(p)+'/')]
        expected={'Admission':['GroupedConstruction'],'Gap':['Patchelf.Elf.SourceInsertion.Preparation']}[n]
        assert {x for x in direct}=={p.joinpath(*m.split('.')).with_suffix('.olean') for m in expected}
        run('lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean');assert sha(w/(n+'.olean'))==r['olean']
        run('leanchecker',n)
    for n,k in [('Probe','probe'),('Boundary','boundary'),('Literal','literal'),('FamilyCases','families')]:
        assert run('lean','-DwarningAsError=true',str(here/(n+'.lean')))==db['controls'][k],n
    print('195 verified parents; two strict proof leaves and kernels; exact source-family, boundary and literal outcomes')
