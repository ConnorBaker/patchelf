"""Run the frozen Lean reader and both setter CLIs on independent matched inputs."""
import argparse,ast,concurrent.futures,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
from records import records,with_ordinal
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'runtime-symbol-runpath-choice-independent'))
import fixtures

parser=argparse.ArgumentParser()
for k in ['lake','mathlib','imports','relocation','symbols','out']:parser.add_argument('--'+k,required=True,type=Path)
a=parser.parse_args();out=Path(tempfile.mkdtemp(prefix='relative paths with spaces ',dir=a.out.resolve()))
clean={k:v for k,v in os.environ.items() if k in ('HOME','PATH','LANG','LC_ALL','TMPDIR')}
clean['LEAN_PATH']=str(a.imports.resolve())
clean['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=clean,text=True).strip()
sha=lambda b:hashlib.sha256(b).hexdigest()
def lean(mod,args):
    return subprocess.run([a.lake.with_name('lean'),'--run',mod,*args],cwd=out,env=clean,text=True,capture_output=True,timeout=120)
def read(path):
    r=lean(here/'ReadRelocations.lean',[path]);assert r.returncode==0,(r.stdout,r.stderr)
    if r.stdout.startswith('ERROR '):return r.stdout.strip()
    return [[[i,bytes(t).hex() if defined else None] for i,defined,t in xs] for xs in ast.literal_eval(r.stdout.replace('true','True').replace('false','False'))]
apt=Path('/usr/bin/apt').read_bytes();bt=Path('/usr/bin/bluetooth-sendto').read_bytes()
assert sha(apt)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
assert sha(bt)=='3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124'
f=fixtures.fixtures(apt);b=bytearray(f['nonzero-empty']);struct.pack_into('<Q',b,fixtures.sections(apt)[5][0]+32,72)
main,plt=records(apt)
assert main[0]['code']==1027 and plt[0]['ordinal']==3 and plt[0]['code']==1026
first,second=plt[:2]
swap=with_ordinal(with_ordinal(apt,first,second['ordinal']),second,first['ordinal'])
mut=bytearray(apt)
struct.pack_into('<Q',mut,first['offset'],first['site']+8)
struct.pack_into('<I',mut,first['offset']+8,1025)
struct.pack_into('<q',mut,first['offset']+16,first['addend']+7)
inputs={'apt':apt,'bluetooth':bt,'short-fresh':f['short-count'],'short-stored':bytes(b),
    'relative-unmapped':with_ordinal(apt,main[0],0xfffffffe),'duplicate':with_ordinal(apt,second,first['ordinal']),
    'swap':swap,'site-type-addend':bytes(mut)}
for n,data in inputs.items():(out/(n+'.elf')).write_bytes(data)
ref='$ORIGIN/lib';lib='libc.so.6'
# Each row selects either the actual research setter or the previously selected strong setter.
cases=[('apt-fresh','apt',ref,'new','fresh'),('apt-stored','apt',lib,'new','stored'),
       ('bt-stored','bluetooth',lib,'new','stored'),('bt-missing','bluetooth',ref,'new','source outside'),
       ('short-fresh-refusal','short-fresh',ref,'new','overlaps relocation/name'),('short-fresh-prior','short-fresh',ref,'set','fresh'),
       ('short-stored','short-stored',lib,'new','stored'),('short-stored-prior','short-stored',lib,'fresh','fresh'),
       ('unmapped','relative-unmapped',ref,'new','error'),('unmapped-prior','relative-unmapped',ref,'set','fresh')]
def case(c):
    label,n,text,op,want=c;target=label+' dest';src=n+'.elf';sentinel=b'preserve old output';(out/target).write_bytes(sentinel)
    mod=(a.relocation/'RelocationChoiceMain.lean') if op=='new' else (a.symbols/'SymbolRunpathMain.lean')
    r=lean(mod,([op] if op!='new' else [])+[src,target,text])
    data=(out/target).read_bytes();assert (out/src).read_bytes()==inputs[n]
    rec=dict(name=label,op=op,text=text,input=sha(inputs[n]),exit=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip())
    if want not in ('fresh','stored'):
        assert r.returncode!=0 and data==sentinel and (want=='error' or want in r.stderr),(c,rec)
        rec['sentinel_preserved']=True
    else:
        assert r.returncode==0 and r.stdout.strip().endswith('.'+want) and data!=sentinel,(c,rec)
        rec['target']=sha(data)
        if n!='relative-unmapped':
            source=records(inputs[n]);targetRows=records(data)
            rec['raw_rows_equal']=source==targetRows
            sourceObserved=read(src);targetObserved=read(target)
            assert sourceObserved==[[r['name'] for r in role] for role in source]
            assert targetObserved==[[r['name'] for r in role] for role in targetRows]
            rec['actual_selected_names_equal']=sourceObserved==targetObserved
            if op=='new':assert rec['raw_rows_equal'] and rec['actual_selected_names_equal']
            else:assert not rec['actual_selected_names_equal']
            rec['first_plt_names']=[source[1][0]['name'],targetRows[1][0]['name']]
    return rec
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:result=list(ex.map(case,cases))
def get(n):return read(n+'.elf')
reads={n:get(n) for n in ('apt','duplicate','swap','site-type-addend','short-fresh','short-stored','relative-unmapped')}
for n,v in reads.items():
    if n=='relative-unmapped':assert isinstance(v,str)
    else:assert v==[[r['name'] for r in rs] for rs in records(inputs[n])]
assert reads['apt']==reads['site-type-addend'] and records(apt)!=records(inputs['site-type-addend'])
assert reads['duplicate'][1][0]==reads['duplicate'][1][1] and reads['swap'][1][:2]==reads['apt'][1][:2][::-1]
nativeDir=Path(subprocess.check_output([sys.executable,here/'native_control.py','--out',out],text=True).strip())
native=json.loads((nativeDir/'native.json').read_text())
for name in ['original','relative','relative-unmapped','jump','uncounted-original','uncounted-other','uncounted-unmapped']:
    val=read(str((nativeDir/name).relative_to(out)))
    if name.endswith('-unmapped'):assert isinstance(val,str)
    else:assert val==[[r['name'] for r in role] for role in records((nativeDir/name).read_bytes())]
    native[name]['actual_lean']=val
report=dict(cases=result,lean_reads=reads,native=native)
(out/'replay.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'replay.json',flush=True)
