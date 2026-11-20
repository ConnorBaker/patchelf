"""Exercise the real native flag entry and inspect DYNAMIC and GNU names independently."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import resource
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for k in ('binary','fixture','cache-seed','out'):
    p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--enforce',action='store_true')
args=p.parse_args();exe=args.binary.resolve();fixture=args.fixture.resolve()
args.out.mkdir(exist_ok=True,parents=True)
work=Path(tempfile.mkdtemp(prefix='public world ',dir=args.out.resolve()))
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL')}
def call(tool,*argv,world=None):
    e=env if world is None else env|{'LD_BIND_NOW':'1','LD_LIBRARY_PATH':str(fixture/world)}
    return subprocess.run([str(tool),*map(str,argv)],env=e,cwd=work,capture_output=True,text=True,
                          timeout=15,preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
def sha(b):return hashlib.sha256(b).hexdigest()
oracle=(Path(__file__).resolve().parent.parent/'needed-substitution'/'replay.py').read_bytes()
assert sha(oracle)=='b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6'
nodes=[n for n in ast.parse(oracle).body if getattr(n,'name','') in ('u16','u64','inspect')]
ns={'struct':struct};exec(compile(ast.Module(nodes,[]),'independent-inspector','exec'),ns)
def observe(raw):
    o,rtrows,sh,pool=ns['inspect'](raw)
    dyn,=[s for s in sh if s[1]==6]
    link=sh[dyn[6]];ds=raw[link[4]:link[4]+link[5]]
    def at(ds,n):
        end=ds.find(b'\0',n)
        return ds[n:end].decode() if n < len(ds) and end!=-1 else None
    linked=[]
    for i in range(dyn[4],dyn[4]+dyn[5],16):
        t,n=struct.unpack_from('<QQ',raw,i)
        if not t:break
        if t==1:linked.append(at(ds,n))
    return dict(needed_runtime=o['needed'],needed_section=linked,
                verneed_runtime=[v['filename'] for v in o['runtime']],verneed_section=[v['filename'] for v in o['section']],
                records=[[(v['revision'],v['aux']) for v in o[k]] for k in ('runtime','section')],
                unknown=o['unknown'])
def note(data):
    _,_,sh,_=ns['inspect'](data)
    shstr=sh[struct.unpack_from('<H',data,62)[0]]
    names=data[shstr[4]:shstr[4]+shstr[5]]
    return next((s for s in sh if names[s[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache'),None)
src=fixture/'original-consumer'
cross=bytearray((fixture/'divergent-consumer').read_bytes()); _,_,sh,_=ns['inspect'](cross)
d,=[i for i,s in enumerate(sh) if s[1]==6]; v,=[i for i,s in enumerate(sh) if s[1]==0x6ffffffe]
base=struct.unpack_from('<Q',cross,40)[0];stride=struct.unpack_from('<H',cross,58)[0]
for i,j in [(d,sh[v][6]),(v,sh[d][6])]:struct.pack_into('<I',cross,base+stride*i+40,j)
x=work/'cross';x.write_bytes(cross)
bad=bytearray(src.read_bytes());_,_,sh,_=ns['inspect'](bad)
v,=[s for s in sh if s[1]==0x6ffffffe];struct.pack_into('<I',bad,v[4]+8,4);struct.pack_into('<I',bad,v[4]+16,0)
alias=work/'terminating-overlap';alias.write_bytes(bad)
a,b='libalpha.so','libbeta.so'
swap=[(a,b),(b,a)]
path=fixture/'divergent-consumer'
cases=[
 ('swap',src,swap,'ok','exchanged'),
 ('chain',src,[(a,b),(b,'libgamma.so')],'ok',None),
 ('repeat-key',src,[(a,'not-there.so'),*swap],'ok','exchanged'),
 ('duplicates',fixture/'repeated-needed',swap,'ok',None),
 ('unknown',fixture/'opaque-tag',swap,'ok',None),
 ('untouched',src,[('not-present','new.so')],'identity','original'),
 ('self',src,[(a,a)],'identity','original'),
 ('split-common-suffix',fixture/'split-consumer',[(a,'alpha.so')],'ok','suffix'),
 ('different-views',path,[(a,'alpha.so'),('libzebra.so','zebra.so')],'ok','suffix'),
 ('cross-suffix',x,[(a,'alpha.so'),('libzebra.so','zebra.so')],'ok','suffix'),
 ('cross-incompatible',x,[(a,'alpha.so'),('libzebra.so',b)],'good-or-decline',None),
 ('separate-new-names',path,[(a,'libnew.so'),('libzebra.so','version-new.so')],'ok',None),
 ('alias-refusal',alias,[(a,'alpha.so')],'good-or-decline',None),
 ('nochange-alias',alias,[],'identity',None),
 ('inconsistent-count',fixture/'zero-count-consumer',swap,'good-or-decline',None),
 ('cached-nochange',args.cache_seed,[('missing','new.so')],'identity',None),
 ('cached-swap',args.cache_seed,swap,'ok','exchanged')]
sent=b'output sentinel cannot become old bytes'
rows=[]
def run(label,file,replace,goal,world):
    replace=replace or [('missing','newname')]
    original=file.read_bytes();old=observe(original);mapping=dict(replace)
    expected={k:[mapping.get(n,n) for n in names] if k.startswith(('verneed','needed')) else names for k,names in old.items()}
    flags=[x for left,right in replace for x in ('--replace-needed',left,right)]
    out=work/(label+'.out');out.write_bytes(sent)
    r=call(exe,*flags,'--output',out,file)
    result=dict(label=label,source_sha256=sha(original),request=replace,exit=r.returncode,source_unchanged=file.read_bytes()==original)
    assert result['source_unchanged']
    if r.returncode:
        result.update(diagnostic=r.stderr.strip().replace(str(work),'$WORK'),sentinel_unchanged=out.read_bytes()==sent,pass_case=goal=='good-or-decline' and out.read_bytes()==sent)
    else:
        data=out.read_bytes();got=observe(data)
        result.update(output_sha256=sha(data),dual_names=[got[k] for k in ('needed_runtime','needed_section','verneed_runtime','verneed_section')],
                      aux_retained=got['records']==old['records'],dual_effect=got==expected,identity=data==original)
        result['pass_case']=got==expected and (goal!='identity' or data==original)
        if label.startswith('cached'):
            prev=note(original);assert prev
            result['note_retained']=note(data) is not None
            if label=='cached-swap':result['note_bytes_scrubbed']=not any(data[prev[4]:prev[4]+prev[5]])
            result['pass_case'] &= result['note_retained']==(label=='cached-nochange') and result.get('note_bytes_scrubbed',True)
        if world and got==expected:
            out.chmod(0o755);r=call(out,world=world)
            result['native']={world:r.returncode};result['pass_case'] &= r.returncode==0
            if label=='swap':
                holder=call(out,world='original')
                result['native']['original']=holder.returncode
                result['pass_case'] &= holder.returncode!=0 and 'V_alpha' in holder.stderr and 'V_beta' in holder.stderr
    rows.append(result);return out
for case in cases:run(*case)
# Subsequent invocation acts on prior names, unlike simultaneous substitution on the original occurrences.
dst=run('sequential-first',src,[(a,b)],'ok',None)
if dst.read_bytes()!=sent:run('sequential-second',dst,[(b,a)],'ok',None)
# Replace in-place as well: an unsuccessful edit must not damage the original inode contents.
inplace=work/'in-place-overlap'; inplace.write_bytes(alias.read_bytes())
old=inplace.read_bytes()
r=call(exe,'--replace-needed',a,'alpha.so',inplace)
after=inplace.read_bytes()
valid=(r.returncode!=0 and after==old) or (r.returncode==0 and observe(after)['records']==observe(old)['records']
    and observe(after)['needed_runtime'][0]=='alpha.so')
rows.append(dict(label='in-place-overlap',source_sha256=sha(old),output_sha256=sha(after),exit=r.returncode,
                 unchanged=old==after,pass_case=valid))
data=dict(executable_sha256=sha(exe.read_bytes()),cases=rows)
receipt=work/'public.json';receipt.write_text(json.dumps(data,indent=2)+'\n')
print(receipt); print('mismatches:',[r['label'] for r in rows if not r['pass_case']])
if args.enforce:assert all(r['pass_case'] for r in rows)
