from pathlib import Path
import json, shutil, hashlib, struct, subprocess, sys, importlib.util
import argparse, os
parser=argparse.ArgumentParser(description="MIPS MAP source/update comparison")
for key in ["out","suite","repo","cce","f233","upstream"]:
    parser.add_argument("--"+key,required=True,type=Path)
args=parser.parse_args()
d=args.out.resolve();d.mkdir()
suite=args.suite.resolve()
r=args.repo.resolve()
here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("history",here.parent.parent/'observe-mips.py')
hist=importlib.util.module_from_spec(spec);spec.loader.exec_module(hist)
base=suite/'cross-mips/automake/tests/main'
missing=d/'main-missing'
prefix=suite/'cross-mips/prefix'
subprocess.run([prefix/'usr/bin/mipsel-linux-gnu-objcopy','--remove-section','.rld_map',base,missing],
               check=True,env=dict(os.environ,LD_LIBRARY_PATH=str(prefix/'usr/lib/aarch64-linux-gnu')))
tools={n:getattr(args,n).resolve() for n in ['cce','f233','upstream']}
def locations(bs):
    e='<' if bs[5]==1 else '>'
    tbl,=struct.unpack_from(e+'I',bs,28)
    size,n=struct.unpack_from(e+'HH',bs,42)
    ps=[struct.unpack_from(e+'8I',bs,tbl+size*i) for i in range(n)]
    dyn,=[p for p in ps if p[0]==2]
    active=[]
    for k in range(dyn[4]//8):
        pos=dyn[1]+k*8
        t,v=struct.unpack_from(e+'II',bs,pos)
        if not t:break
        active.append((t,v,pos+4,dyn[2]+k*8))
    return e,ps,active
def observe(path):
    bs=path.read_bytes(); e,ps,rows=locations(bs)
    out={}
    for tag,label in [(0x70000016,'abs'),(0x70000035,'rel')]:
        hits=[(v if label=='abs' else (v+va)%2**32) for t,v,_,va in rows if t==tag]
        out[label]=[(addr,[(p[6],'file' if addr+4<=p[2]+p[4] else 'memory') for p in ps if p[0]==1 and p[2]<=addr and addr+4<=p[2]+p[5]]) for addr in hits]
    return out
def alternate(p,name):
    bs=bytearray(p.read_bytes());e,ps,rows=locations(bs)
    for t,_,pos,va in rows:
        if t in (0x70000016,0x70000035): struct.pack_into(e+'I',bs,pos,0x424000 if t==0x70000016 else (0x424000-va)%2**32)
    q=d/name;q.write_bytes(bs);q.chmod(0o755);return q
def guest(p):
    cmd=[suite/'usr/bin/qemu-mipsel-static','-L',suite/'cross-mips/prefix/usr/mipsel-linux-gnu','-E',f'LD_LIBRARY_PATH={suite}/cross-mips/automake/tests',p]
    proc=subprocess.run(cmd,capture_output=True,timeout=5)
    return [proc.returncode,proc.stdout.decode(),proc.stderr.decode()]
basefiles={'named':base,'missing':missing,'other-named':alternate(base,'other-named-source'),'other-missing':alternate(missing,'other-missing-source')}
for end in ['mips','mipsel']:
    input=d/f'no-rpath-{end}'
    input.write_bytes(subprocess.check_output(['git','-C',r,'show',f'2b4b49d:tests/no-rpath-prebuild/no-rpath-{end}']))
    basefiles[end]=input
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if sha(base)!='d6576db36bb94157601b75d8e6d8c5e3ffb0403a0c0811b9881bf17a1812e43d':raise ValueError("wrong main fixture")
if sha(missing)!='2ab744e33712a34e446c25ba21b8c39cb9accc1ea8cd9da38ea0b64812c810b6':raise ValueError("wrong missing-section fixture")
result={}
for k,source in basefiles.items():
    data={'before':observe(source),'input':sha(source),'ops':{}}
    if k not in ['mips','mipsel']:
        data['guest']=guest(source)
        if 'missing' not in k:data['history_before']=hist.mapping(source)
    for op,flags in [('grow',['--force-rpath','--set-rpath','/new/location']),('drop',['--remove-needed',('libfoo.so' if k not in ['mips','mipsel'] else 'libc.so.6')])]:
        for t,exe in tools.items():
            f=d/(k+'-'+op+'-'+t);shutil.copyfile(source,f);f.chmod(0o755)
            cmd=subprocess.run([exe,*flags,f],capture_output=True)
            info={'rc':cmd.returncode,'stderr':cmd.stderr.decode(),'after':observe(f),'output':sha(f)}
            if k not in ['mips','mipsel'] and op=='grow':
                info['guest']=guest(f)
                if 'missing' not in k:info['history_after']=hist.mapping(f)
            data['ops'][op+'-'+t]=info
    result[k]=data
(d/'result.json').write_text(json.dumps(result,indent=2)+'\n')

from debug import probe
files={'named-source':base,'other-named-source':basefiles['other-named'],'other-missing-source':basefiles['other-missing']}
for key in ['other-named-grow-cce','other-named-grow-f233','other-named-grow-upstream','other-missing-grow-cce']:
    files[key]=d/key
debugs={key:probe(suite,p) for key,p in files.items()}
(d/'debug.json').write_text(json.dumps(debugs,indent=2)+'\n')
def observed(row):
    return [row['stop'],row['entry'],bool(int(row['named'],16)),bool(int(row['alternate'],16)),list(row['pointed_r_version'].values())]
oracle=json.loads((here/'debug.json').read_text())
for key,row in debugs.items():
    if observed(row)!=observed(oracle[key]):raise ValueError((key,row))
expected=json.loads((here/'result.json').read_text())
if result!=expected:
    # JSON has no tuple representation.
    if json.loads(json.dumps(result))!=expected:raise ValueError("edit or guest result differs")
provenance={name:sha(p) for name,p in tools.items()}
for name,p in {'guest-loader':prefix/'usr/mipsel-linux-gnu/lib/ld.so.1','emulator':suite/'usr/bin/qemu-mipsel-static'}.items():provenance[name]=sha(p)
(d/'tools.json').write_text(json.dumps(provenance,indent=2)+'\n')
print("Matched 36 actual edits, guest runs and seven loader memory snapshots")
