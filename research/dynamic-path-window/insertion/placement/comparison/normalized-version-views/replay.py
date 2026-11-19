"""Replay the public Path and physical cleanup comparisons on independently built variants."""
from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess,tempfile
ap=argparse.ArgumentParser(description=__doc__)
for arg in ['lake','mathlib','original-imports','normalized-imports','ablation-imports','original-bundle','fixture','output']:
    ap.add_argument('--'+arg,required=True,type=Path)
args=ap.parse_args();k=Path(__file__).resolve().parent;args.output.mkdir(parents=True,exist_ok=True)
out=Path(tempfile.mkdtemp(prefix='normalized-replay-',dir=args.output.resolve()));sha=lambda data:hashlib.sha256(data).hexdigest()
data=args.fixture.read_bytes(); assert sha(data)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
sht=struct.unpack_from('<Q',data,40)[0];sh=sht+6*64
def sample(name,raw):
    dst=out/(name+'.elf')
    assert not dst.exists()
    dst.write_bytes(raw)
    return dst
sources={'ordinary':sample('ordinary',data)}
b=bytearray(data);b[4096:4128]=data[880:912];struct.pack_into('<Q',b,sh+24,4096)
sources['split']=sample('split',b)
assert b[0x2f0+92:0x2f0+95]==b'$OR'
b[0x2f0+92:0x2f0+95]=b'V1\x00';struct.pack_into('<I',b,4096+24,92)
sources['different-indices']=sample('different-indices',b)
struct.pack_into('<H',b,4096+20,1);sources['different-flags']=sample('different-flags',b)
b=bytearray(data);shstr=struct.unpack_from('<Q',b,sht+25*64+24)[0];name=shstr+struct.unpack_from('<I',b,sh)[0]
assert b[name:name+15]==b'.gnu.version_r\0'
b[name+13]=ord('d');struct.pack_into('<I',b,sh+4,0x6ffffffd)
for i,tag in [(21,0x6ffffffc),(22,0x6ffffffd)]:
    q=0xfde0+16*i;assert struct.unpack_from('<Q',b,q)==(tag+2,);struct.pack_into('<Q',b,q,tag)
ix=struct.unpack_from('<I',b,0x388)[0];h=struct.unpack_from('<I',b,0x380)[0]
struct.pack_into('<HHHHIII',b,880,1,0,2,1,h,20,0);struct.pack_into('<II',b,900,ix,0)
sources['defined']=sample('defined',b)
imports={'original':args.original_imports,'normalized':args.normalized_imports,'ablation':args.ablation_imports}
observations=[]
def run(version,cli,src,op,exitcode,expected):
    argv=[str(args.lake.resolve()),'env','lean','--run',str(cli.resolve()),str(src),*map(str,op)]
    before=sha(src.read_bytes())
    res=subprocess.run(argv,cwd=args.mathlib.resolve(),env=dict(os.environ,LEAN_PATH=str(imports[version].resolve())),capture_output=True,text=True)
    actual=(res.stdout+res.stderr).strip()
    record={'version':version,'command':argv,'expected_exit':exitcode,'actual_exit':res.returncode,'expected':expected,
            'actual':actual,'source_before':before,'source_after':sha(src.read_bytes()),'cli':sha(cli.read_bytes())}
    observations.append(record)
    record['pass']=before==record['source_after'] and res.returncode==exitcode and actual==expected
    return record
cli=args.original_bundle/'sources/TypedRunInsertion.lean'
pins=json.loads((k/'pins.json').read_text());assert sha(cli.read_bytes())==pins['parent']['TypedRunInsertion']
emitted={}
for name,src in sources.items():
    for op in ['runpath','roundtrip']:
        hashes={}
        for ver in ['original','normalized']:
            dest=out/(name+'-'+op+'-'+ver+'.elf');assert not dest.exists()
            accepts=name!='different-flags' and (ver=='normalized' or name in ('ordinary','defined'))
            obs=run(ver,cli,src,[dest,op,'xxxxxxxx'],0 if accepts else 1,
                    '' if accepts else 'uncaught exception: runtime and section version declarations disagree')
            obs['output']=sha(dest.read_bytes()) if dest.exists() else None;obs['pass'] &= dest.exists()==accepts
            hashes[ver]=obs['output'];emitted[name,op,ver]=dest
        if name in ('ordinary','defined'):obs['pass'] &= hashes['original']==hashes['normalized']
        print(name,op,obs['pass'],flush=True)
b=bytearray(emitted['different-indices','runpath','normalized'].read_bytes())
assert struct.unpack_from('<QQ',b,0xfc20)==(29,107);struct.pack_into('<Q',b,0xfc28,92)
alias=sample('section-string-path-alias',b)
c=bytearray(b);struct.pack_into('<Q',c,sh+8,0);unallocated=sample('nonallocated-alias',c)
for i,off,va,width,typ in [(3,4096,880,8,4),(4,4104,888,24,0x6474e550)]:
    q=64+56*i;assert struct.unpack_from('<I',b,q)==(typ,);struct.pack_into('<IIQQQQQQ',b,q,1,4,off,va,va,width,width,1)
fragments=sample('fragment-backed-allocated-alias',b)
for src,coherent in [(alias,False),(unallocated,True),(fragments,True)]:
    for ver in ['normalized','ablation']:
        expected='index=92;site=1820;source=86;'
        if ver=='normalized':
            expected+='hasStringUse=true;reclaim=false;seed=86;pool=86;checkedPath='+('ok' if coherent else 'actual output fails retained joint observations')
        else:expected+='hasStringUse=false;reclaim=true;seed=88;pool=88;checkedPath=runtime and section version declarations disagree'
        run(ver,k/'diagnostics/NormalizedCleanupMain.lean',src,['replacement'],0,expected)
    hit='[]' if coherent else '["sourceSectionCoherence", "targetSectionCoherence"]'
    run('normalized',k/'diagnostics/NormalizedCleanupDiagnostics.lean',src,['replacement'],0,'failures='+hit+';counts=30')
report={'cases':observations,'pass':all(x['pass'] for x in observations),'original_immutable':args.fixture.read_bytes()==data}
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out,report['pass'],flush=True)
raise SystemExit(int(not(report['pass'] and report['original_immutable'])))
