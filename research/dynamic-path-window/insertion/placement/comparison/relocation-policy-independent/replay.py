"""Exercise both query policies on the same inputs, plus the frozen legacy and selected actual setters."""
from pathlib import Path
import argparse,ast,hashlib,json,os,subprocess,sys,struct,tempfile,concurrent.futures
here=Path(__file__).resolve().parent;former=here.parent/'relocation-choice-independent'
sys.path[:0]=[str(former),str(here.parent/'runtime-symbol-runpath-choice-independent')]
from records import records,with_ordinal
import fixtures
p=argparse.ArgumentParser()
for k in ('lake','mathlib','new_imports','old_imports','new_source','old_source','out'):p.add_argument('--'+k.replace('_','-'),required=True,type=Path)
a=p.parse_args();out=Path(tempfile.mkdtemp(prefix='RUNPATH two meanings ',dir=a.out.resolve()))
sha=lambda b:hashlib.sha256(b).hexdigest()
apt=Path('/usr/bin/apt').read_bytes();bt=Path('/usr/bin/bluetooth-sendto').read_bytes();assert sha(apt).startswith('83ecc278c77ef74fee') and sha(bt).startswith('3d5253cf914dc')
main,plt=records(apt);assert main[0]['code']==1027 and plt[0]['code']==1026
first=main[0];slot=plt[0];f=fixtures.fixtures(apt)
stored=bytearray(f['nonzero-empty']);struct.pack_into('<Q',stored,fixtures.sections(apt)[5][0]+32,72)
def change(b,p,fmt,value):
    r=bytearray(b);struct.pack_into(fmt,r,p,value);return bytes(r)
def kind(r,code,data=apt):return change(data,r['offset']+8,'<I',code)
large=0xfffffffe
inputs={'apt':apt,'bt':bt,'relative':with_ordinal(apt,first,large),'jump':with_ordinal(apt,slot,large),
 'none0':kind(first,0,with_ordinal(apt,first,large)), 'none256':kind(first,256,with_ordinal(apt,first,large)),
 'unknown':kind(first,1032),'short-fresh':f['short-count'],'short-stored':bytes(stored),
 'duplicate':with_ordinal(apt,plt[1],slot['ordinal']),'addend':change(apt,slot['offset']+16,'<q',8)}
def env(imports):
    e={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};e['LEAN_PATH']=str(imports)
    e['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],env=e,cwd=a.mathlib,text=True).strip();return e
oldenv,newenv=env(a.old_imports),env(a.new_imports)
def lean(file,args,environment):
    return subprocess.run([a.lake.with_name('lean'),'--run',file,*args],cwd=out,env=environment,text=True,capture_output=True,timeout=180)
for n,b in inputs.items():(out/n).write_bytes(b)
def pairread(files):
    r=lean(here/'ReadPolicy.lean',files,newenv);assert r.returncode==0,(r.stdout,r.stderr)
    lines=r.stdout.splitlines();assert len(lines)==2*len(files),(len(lines),list(files),r.stdout[:240])
    def decode(s):
        if s.startswith('ERROR '):return s
        return [[[i,bytes(txt).hex() if present else None] for i,present,txt in role] for role in ast.literal_eval(s.replace('true','True').replace('false','False'))]
    return {name:[decode(lines[2*i]),decode(lines[2*i+1])] for i,name in enumerate(files)}
read=pairread(list(inputs))
for name,(al,ty) in read.items():
    if name in ['relative','none0','none256']:
        assert isinstance(al,str) and 'mapping' in al and ty==read['apt'][1]
    elif name=='jump':assert 'mapping' in al and 'mapping' in ty
    else:
        rows=records(inputs[name]);assert al==[[r['name'] for r in rs] for rs in rows]
        if name=='unknown':assert 'unsupported AArch64 relocation type' in ty
        else:assert ty==[[r['name'] for r in rs if r['code'] in [257,1025,1026]] for rs in rows]
assert read['apt']==read['addend'] and read['duplicate'][1][1][:2]==[read['apt'][1][1][0]]*2
cases=[
 ('apt', '$ORIGIN/lib','fresh','fresh'),('apt','libc.so.6','stored','stored'),('bt','libc.so.6','stored','stored'),
 ('relative','$ORIGIN/lib','mapping','fresh'),('none0','$ORIGIN/lib','mapping','fresh'),('none256','$ORIGIN/lib','mapping','fresh'),
 ('unknown','$ORIGIN/lib','fresh','unsupported'),('jump','$ORIGIN/lib','mapping','mapping'),
 ('short-fresh','$ORIGIN/lib','overlaps','overlaps'),('short-stored','libc.so.6','stored','stored')]
def write(c):
    n,text,old,new=c;result={}
    for name,folder,e,want in [('old',a.old_source,oldenv,old),('new',a.new_source,newenv,new)]:
        dest=name+' '+n+' '+text.replace('/','_');target=out/dest;target.write_bytes(b'sentinel')
        r=lean(folder/'RelocationChoiceMain.lean',[n,dest,text],e);assert (out/n).read_bytes()==inputs[n]
        info=dict(exit=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip())
        if want in ('stored','fresh'):
            assert r.returncode==0 and r.stdout.strip().endswith('.'+want),(c,name,info)
            info.update(target=sha(target.read_bytes()),filename=dest)
        else:assert r.returncode!=0 and want in r.stderr and target.read_bytes()==b'sentinel',(c,name,info)
        result[name]=info
    if old==new and old in ('fresh','stored'):assert result['old']['target']==result['new']['target']
    return dict(input=n,source_sha256=sha(inputs[n]),request=text,**result)
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as workers:
    runs=list(workers.map(write,cases))
dest=[r['new']['filename'] for r in runs if 'filename' in r['new']]
checked=pairread(dest)
for r in runs:
    if 'filename' in r['new']:assert checked[r['new']['filename']][1]==read[r['input']][1]
(out/'replay.json').write_text(json.dumps(dict(inputs={n:sha(b) for n,b in inputs.items()},reads=read,writes=runs,output_reads=checked),indent=2)+'\n')
print(out/'replay.json')
