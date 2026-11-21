"""Exercise the actual batch argument parser, flag handler and write on both VM products."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import runpy
import subprocess
import tempfile

here = Path(__file__).resolve().parent
ns = {'__file__': str(here.parent / 'replay.py')}
exec((here.parent / 'replay.py').read_text().split('p=argparse.ArgumentParser()')[0], ns)
sha, summary, prepare, git = [ns[k] for k in ['sha', 'summary', 'prepare', 'git']]
p = argparse.ArgumentParser()
p.add_argument('lean', type=Path, nargs='?')
p.add_argument('product', nargs='?')
p.add_argument('candidate', nargs='?')
p.add_argument('--native', type=Path)
p.add_argument('--reference', type=Path)
p.add_argument('--native-only',type=Path)
p.add_argument('--write-receipt', action='store_true')
opts = p.parse_args()
base = bytearray(gzip.decompress((here.parents[1]/'version-filename-origin/source.gz').read_bytes()))
base[772:780] = bytes.fromhex('01000000cd000000')
assert sha(base)=='763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea'
split = bytearray(prepare['prepare'](base, 'split-order'))
_, pos, size = prepare['roots'](split)
a, b = [i for i in range(pos, pos+size, 8) if struct.unpack_from('<I',split,i)[0]==1][:2]
split[a:a+8], split[b:b+8] = split[b:b+8], split[a:a+8]
assert summary(split)['roles']['linked'] != summary(split)['roles']['runtime']
watch = bytearray(base)
q, _ = next((q,h) for q,h in prepare['prog'](base) if h[0]==0)
struct.pack_into('<8I',watch,q,0x6ffea000,7,0x400007,0x400007,1,1,4,1)
def auxiliary(data):
    phoff=struct.unpack_from('<I',data,28)[0]
    progs=[struct.unpack_from('<8I',data,phoff+i*32) for i in range(struct.unpack_from('<H',data,44)[0])]
    def at(va):
        owners=[r for r in progs if r[0]==1 and r[2]<=va<r[2]+r[4]]
        assert len(owners)==1
        r=owners[0]
        return r[1]+va-r[2]
    hdr,linked,size=prepare['roots'](data)
    shoff=struct.unpack_from('<I',data,32)[0]
    pool=struct.unpack_from('<I',data,shoff+40*struct.unpack_from('<I',data,hdr+24)[0]+16)[0]
    dyn=next(r for r in progs if r[0]==2)
    results=[]
    for start,n,linkedPool in [(linked,size,pool),(at(dyn[2]),dyn[4],None)]:
        rows=[]
        for i in range(start,start+n,8):
            tag,value=struct.unpack_from('<II',data,i)
            if tag==0:break
            rows.append((tag,value))
        p=linkedPool if linkedPool is not None else at(next(v for k,v in rows if k==5))
        results.append([data[p+v:data.index(0,p+v)].decode() for k,v in rows if k==0x7ffffffd])
    return results
aux = bytearray(base)
_, pos, size = prepare['roots'](aux)
pathCell, _, name = next(prepare['slots'](aux,pos,size))
null = next(i for i in range(pos,pos+size,8) if struct.unpack_from('<I',aux,i)[0]==0)
# Insert an auxiliary reader in a disposable pre-terminator cell, preserving the terminator and its old payload.
disposable=next(i for i in range(pos,null,8) if struct.unpack_from('<I',aux,i)[0] == 21)
struct.pack_into('<II',aux,disposable,0x7ffffffd,name)
assert sha(Path('/bin/true').read_bytes())=='a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88'
sources = {'main':base,'split':split,'watch':watch,'aux':aux,
           'cache':prepare['prepare'](base,'cache'),'host':bytearray(Path('/bin/true').read_bytes())}
provider=gzip.decompress((here.parents[1]/'mode-only/native-799efe3a/fixtures/provider.elf.prepared.gz').read_bytes())
assert sha(provider)=='3d649928250fb34127f8b565a0e1ba0b40f71f997aefeaf27baf52f44b4030a4'
sources['provider']=provider
factory=here.parent/'retained/fixtures.py'
make_object=runpy.run_path(str(factory))['make']
for i in (7,8):sources[f'object{i}']=make_object(prepare['prepare'](base,'split-order'),i)
cases = []
def case(kind, old, target, request, force=False, reverse=False, prints=False):
    key = '-'.join(map(str,(kind,old,target,request,force,reverse,prints))).replace('/','_')
    original = bytearray(sources[kind]); original[7] = old
    abi = ['--set-os-abi',target] if target else []
    path = (['--force-rpath'] if force else [])+['--set-rpath',request] if request else []
    args = ((['--print-rpath','--print-os-abi'] if prints else [])+
            (path+abi if reverse else abi+path))
    cases.append((key,kind,bytes(original),args))
for kind in ['main','split','provider']:
    for old,target in [(0,'linux'),(3,'sysv'),(0,'freebsd'),(9,'sysv'),(127,'linux'),(0,'unknown-abi')]:
        for request in ['/nonexistent','.']:
            for force in [False,True]:
                case(kind,old,target,request,force,reverse=force)
    case(kind,0,'linux','.',False,True,True)
    case(kind,0,'linux','/nonexistent',False,True)
    case(kind,0,'linux','/nonexistent',False,False,True)
    case(kind,0,'unknown-abi','.',False,True,True)
for kind in ['main','split','watch','aux','cache','host','object7','object8']:
    case(kind,0,'linux','/nonexistent')
    case(kind,0,'sysv','/nonexistent',True)
    case(kind,0,'linux','.')
    case(kind,0,'linux','')
    case(kind,0,'','/nonexistent')
    case(kind,0,'','.',True)
cases = list({key:(key,kind,original,args) for key,kind,original,args in cases}.values())
def events(text):
    result = {}; key = None
    for line in text.splitlines():
        if line.startswith('CASE '):
            key=line[5:]; result[key]=[]
        elif key: result[key].append(line)
    return result

def runs(folder, label, lp, editor=None):
    d=folder/label;d.mkdir()
    manifest=[]
    for i,(key,kind,original,args) in enumerate(cases):
        src=d/f'{i}.src';dst=d/f'{i}.dst'
        src.write_bytes(original);dst.write_bytes(b'sentinel')
        manifest.append('\t'.join([key,*args,'--output',str(dst),str(src)]))
    (d/'manifest').write_text('\n'.join(manifest))
    if editor is None:
        result=subprocess.run([opts.lean,'--run',here/'Batch.lean',d/'manifest'],
                              env=dict(os.environ,LEAN_PATH=lp),capture_output=True,text=True,check=True)
        stdout,stderr=events(result.stdout),events(result.stderr)
    records={}
    for i,(key,kind,original,args) in enumerate(cases):
        src=d/f'{i}.src';dst=d/f'{i}.dst'
        if editor is not None:
            res=subprocess.run([editor,*args,'--output',dst,src],capture_output=True,text=True)
            status,outs,errs=res.returncode,res.stdout.splitlines(),res.stderr.splitlines()
        else:
            lines=stdout[key]; status=int(lines[-1].split('STATUS ')[1]);outs,errs=lines[:-1],stderr[key]
        data=dst.read_bytes();assert src.read_bytes()==original
        r={'status':status,'stdout':outs,'stderr':errs}
        if status:assert data==b'sentinel'
        else:
            r['sha']=sha(data);r['abi']=data[7]
            if kind!='host': r['roles']=summary(data)['roles']
            if kind=='aux': r['aux']=auxiliary(data)
        records[key]=r
    return records
with tempfile.TemporaryDirectory(prefix='osabi-cli-') as td:
    folder=Path(td)
    if opts.native_only:
        assert not opts.write_receipt
        result=runs(folder,'native','',opts.native_only)
        expected=json.loads(gzip.decompress((here/'commands.json.gz').read_bytes()))['candidate']
        for key,record in result.items():
            if record!=expected[key]:raise ValueError((key,record,expected[key]))
        print(f'{len(result)} native commands agree with the frozen VM receipt')
        raise SystemExit
    old=runs(folder,'prior',opts.product)
    new=runs(folder,'candidate',opts.candidate+os.pathsep+opts.product)
    assert sha(opts.reference.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    cpp=runs(folder,'upstream','',opts.reference)
    if opts.native:
        native=runs(folder,'native','',opts.native)
        assert native==new
for key,kind,original,args in cases:
    group='--set-os-abi' in args and '--set-rpath' in args
    if not group or kind=='host':assert old[key]==new[key],key
    elif old[key]['status']!=1:raise ValueError(key)
# Validate actual active spellings on both independently elected roles.
for key,kind,original,args in cases:
    if kind=='host' or not ('--set-os-abi' in args and '--set-rpath' in args):continue
    rec=new[key]
    if rec['status']!=0:continue
    if kind=='aux': assert rec['aux']==auxiliary(original)==[['/nonexistent'],['/nonexistent']]
    target=args[args.index('--set-os-abi')+1]
    assert rec['abi']=={'sysv':0,'linux':3,'freebsd':9}[target], key
    requested=args[args.index('--set-rpath')+1]
    tag=15 if '--force-rpath' in args else 29
    for role,rows in summary(original)['roles'].items():
        expected=[[tag,requested] if k in (15,29) else [k,n] for k,n in rows]
        assert expected==rec['roles'][role], (key, role)
name=here/'commands.json.gz'
payload=(json.dumps({'old':old,'candidate':new,'upstream':cpp},indent=2)+'\n').encode()
if opts.write_receipt:name.write_bytes(gzip.compress(payload,mtime=0))
else:assert gzip.decompress(name.read_bytes())==payload
print(f'{len(cases)} command pairs; {sum(r["status"]==0 for r in old.values())} prior / {sum(r["status"]==0 for r in new.values())} candidate succeed')
