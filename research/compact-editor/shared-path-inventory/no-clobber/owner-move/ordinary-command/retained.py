"""GNU package publication controls for flagged first-name relocation."""
import argparse, hashlib, json, os, shutil, struct, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('repo',type=Path)
parser.add_argument('result',type=Path)
parser.add_argument('baseline',type=Path)
parser.add_argument('candidate',type=Path)
args=parser.parse_args()
repo=args.repo.resolve()
base=repo/'research/compact-editor/shared-path-inventory/no-clobber'
sys.path[:0]=[str(base/'whole-table'), str(base/'owner-move'), str(repo/'editor/tests')]
from package import build,section,stopped
from fixtures import build as named_package
from comparison import upstream

def digest(b): return hashlib.sha256(b).hexdigest()

def phs(b):
    off=struct.unpack_from('<Q',b,32)[0]
    size,n=struct.unpack_from('<HH',b,54)
    return [(off+i*size,*struct.unpack_from('<IIQQQQQQ',b,off+i*size)) for i in range(n)]

def src(b,role,kind,flag):
    b=bytearray(b); ss,d=section(b,6); start=d[4]; end=stopped(b,start)
    for i in range(start,end,16):
        t=struct.unpack_from('<Q',b,i)[0]
        if t==5: strtab=i+8
        if t==29 and kind=='rpath':struct.pack_into('<QQ',b,i,24,0)
    p,=[p for p in phs(b) if p[1]==2];struct.pack_into('<I',b,p[0]+4,flag)
    if role!='none':
        at={'first':start,'stop':end-16,'pointer':strtab}[role]
        for tab in (s for s in ss if s[1] in (2,11)):
            strings=ss[tab[6]][4];i,=[i for i in range(tab[4],tab[4]+tab[5],tab[9]) if b.startswith(b'libextra.so\0',strings+struct.unpack_from('<I',b,i)[0])]
            struct.pack_into('<HQQ',b,i+6,ss.index(d),d[3]+at-start,8)
    return bytes(b)

def observe(path,n,lib=None):
    env={k:v for k,v in os.environ.items() if k not in ('LD_PRELOAD','LD_LIBRARY_PATH','PATCHELF_DEBUG')}
    if lib: env['LD_LIBRARY_PATH']=str(lib)
    r=subprocess.run([sys.executable,base/'whole-table/guest.py',path,str(n)],capture_output=True,env=env)
    if r.returncode: return {'status':r.returncode}
    return json.loads(r.stdout)

def run(tool,mode,name,source,dest,show=False):
    dest.write_bytes(b'sentinel')
    cmd=[tool,*(['--print-'+mode,'--print-needed'] if show else []),'--no-clobber-old-sections','--set-'+mode,name,'--output',dest,source]
    r=subprocess.run(cmd,capture_output=True)
    b=dest.read_bytes()
    assert r.returncode==0 or b==b'sentinel'
    return {'status':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode(),'file':digest(b)}

with TemporaryDirectory(prefix='patchelf-first-owners-') as tmp:
    w=Path(tmp);original=w/'original';moved=w/'moved';named=w/'named'
    for p in (original,moved,named):p.mkdir()
    donor,off,n,_=build(original,competing=True);file=donor.read_bytes()
    _,d=section(file,6);ss,_=section(file,6);pool=ss[d[6]]
    shutil.copyfile(original/'libearlier.so',moved/'libearlier.so')
    tools={'cpp':upstream(w),'baseline':args.baseline.resolve(),'candidate':args.candidate.resolve()}
    runs={};dest=moved/'output'
    for mode,name in [('rpath','$ORIGIN'),('soname','libnewname.so.1')]:
      for role,flag in [('none',6),('first',6),('stop',6),('pointer',6),('pointer',4),('none',4)]:
        b=src(file,role,mode,flag);source=original/f'{mode}-{role}-{flag}.so';source.write_bytes(b)
        before=observe(source,n,original);assert before['called']==17
        p0,=[p for p in phs(b) if p[1]==2]
        desc={'original': {'sha':digest(b),'pointer_adjusted':before['compiled_strtab_adjusted'],'active_va':before['active_va'],'mode':before['active_mode'],'ph':p0},'tools':{}}
        for label,tool in tools.items():
            bare=run(tool,mode,name,source,dest);pr=run(tool,mode,name,source,dest,True)
            assert {k:v for k,v in bare.items() if k!='stdout'}=={k:v for k,v in pr.items() if k!='stdout'}
            assert bare['stdout']==''
            old_print=subprocess.check_output([tool,'--print-'+mode,source]).decode()
            previous_needed=subprocess.check_output([tool,'--print-needed',source]).decode()
            assert pr['stdout']==old_print+(previous_needed if not pr['status'] else '')
            out=dest.read_bytes();z=dict(bare,printed=pr['stdout'])
            if not bare['status']:
                audit=observe(dest,n); assert audit['called']==17 and audit['fixed']==before['fixed']
                assert any(t==(29 if mode=='rpath' else 14) and val==name for t,val in audit['live'])
                if mode=='soname': assert audit['loaded_by_soname']
                if mode=='rpath':
                    provider=moved/'libearlier.so';away=moved/'temporary-away';provider.rename(away)
                    try: assert observe(dest,n).get('status')
                    finally: away.rename(provider)
                p,=[p for p in phs(out) if p[1]==2]
                assert b[d[4]:d[4]+d[5]]==out[d[4]:d[4]+d[5]] and b[pool[4]:pool[4]+pool[5]]==out[pool[4]:pool[4]+pool[5]]
                sd=section(out,6)[1]; assert p[3]==sd[4] and p[4]==sd[3]==audit['active_va']
                historical=out[p0[0]:p0[0]+56]==b[p0[0]:p0[0]+56]
                rw=next(l[2] for l in phs(out) if l[1]==1 and l[4]<=p[4]<l[4]+l[7])
                z.update(pointer_adjusted=audit['compiled_strtab_adjusted'],active_va=audit['active_va'],map_mode=audit['active_mode'],ph=p,historical_ph_unchanged=historical,load_flags=rw,old_dynamic=digest(bytes(b[d[4]:d[4]+d[5]])),actual_names=audit['live'],provider=audit['called'])
            desc['tools'][label]=z
        runs[f'{mode}/{role}/{flag}']=desc
    named_package(named)
    source=named/'guest';b=source.read_bytes();sd=section(b,6)[1];assert not any(p[1]==2 for p in phs(b))
    for name in ['providers','additional-absent-spelling']:
        key='section-only/'+name;runs[key]={}
        for label,tool in tools.items():
            x=run(tool,'rpath',name,source,dest);y=run(tool,'rpath',name,source,dest,True)
            assert x['file']==y['file'] and x['status']==y['status'];x['printed']=y['stdout']
            if not x['status']:
                dest.chmod(0o755);x['guest']=subprocess.run([dest]).returncode;assert x['guest']==0
                out=dest.read_bytes();assert out[sd[4]:sd[4]+sd[5]]==b[sd[4]:sd[4]+sd[5]]
                x['fresh_print']=subprocess.check_output([tool,'--print-rpath',dest]).decode();assert x['fresh_print']==name+'\n'
            runs[key][label]=x
    args.result.write_text(json.dumps({'tools':{k:digest(p.read_bytes()) for k,p in tools.items()},'cases':runs},indent=2)+'\n')
