"""Compare nominal observation, ordered page origins, and actual glibc provider identity."""
from pathlib import Path
import argparse,hashlib,json,os,re,struct,subprocess,tempfile
from page import fixture
p=argparse.ArgumentParser()
for k in ['world','cli','upstream','loader','libc','lean_project','lake','out']:p.add_argument('--'+k.replace('_','-'),type=Path,required=True)
a=p.parse_args();a=argparse.Namespace(**{k:v.resolve() for k,v in vars(a).items()})
d=Path(tempfile.mkdtemp(prefix='mapped cache ',dir=a.out))
here=Path(__file__).resolve().parent
native_env={'LANG':'C','LC_ALL':'C','LD_DEBUG':'libs'}
env={k:os.environ[k] for k in ('PATH','HOME','LANG','LC_ALL','TMPDIR') if k in os.environ}
pg=os.sysconf('SC_PAGE_SIZE');assert pg==4096
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(args,**kw):return subprocess.run(args,capture_output=True,text=True,check=True,timeout=60,**kw)
def note_count(p):
    s=run([a.lake,'env','lean','--run',here/'Probe.lean',p],cwd=a.lean_project,env=env).stdout
    assert re.search(' COUNT 0$',s.strip()),s
    return 0
def backing(data,page):
    ph=struct.unpack_from('<Q',data,32)[0];sz,n=struct.unpack_from('<HH',data,54)
    ps=[struct.unpack_from('<II6Q',data,ph+sz*i) for i in range(n)]
    note,=[p for p in ps if p[0]==4 and p[3]==0x36000];lo,hi=note[3],note[3]+note[6]
    owners=[(i,p[2]+lo-p[3]) for i,p in enumerate(ps) if p[0]==1 and p[3]<=lo and hi<=p[3]+min(p[5],p[6])]
    assert len(owners)==1
    writes=[]
    for i,p in enumerate(ps):
        if p[0]!=1:continue
        assert (p[2]-p[3])%page==0
        left=p[3]//page*page;right=(p[3]+p[5]+page-1)//page*page
        if lo<right and left<hi:
            assert left<=lo<hi<=right and p[1]&4
            assert not (p[6]>p[5] and p[3]+p[5]<hi and lo<p[3]+p[6])
            writes.append((i,p[2]//page*page+lo-left))
    assert writes and all(o+hi-lo<=len(data) for _,o in writes)
    off=writes[-1][1];present=struct.unpack_from('<I',data,off+8)[0]==0x63a86cb6 and data[off+12:off+18]==b'NixOS\0'
    return dict(nominal=owners[0],ordered=writes,marked=present)
b=(a.world/'hidden').read_bytes();base=json.loads((a.world/'result.json').read_text())
sa,sb=sorted({Path(v).parent for v in base['providers']},key=lambda v:v.name[-1])
app=d/'app';app.write_bytes((a.world/'app').read_bytes());app.chmod(0o755)
def observed(p,expect):
    (d/'librequest.so').write_bytes(p.read_bytes())
    r=run([a.loader,'--inhibit-cache','--library-path',a.libc,app],env=native_env,cwd=d)
    value,provider=r.stdout.strip().splitlines()
    hits=[s.strip() for s in re.findall(r'trying cached file=([^\n]+)',r.stderr) if str(sa) in s or str(sb) in s]
    assert (int(value),provider)==(expect,str((sa if expect==35 else sb)/'libalias.so'))
    return dict(value=int(value),provider=provider,hits=hits)
rows=[]
for case,remap,delta in [('conflict',True,256),('congruent',False,256),('next-4K',True,4096)]:
    f=d/case;f.write_bytes(fixture(b,remap,delta));src=sha(f)
    data=f.read_bytes();maps={page:backing(data,page) for page in (4096,16384,65536)}
    assert [maps[page]['marked'] for page in maps]=={'conflict':[1,1,1],'congruent':[0,0,0],'next-4K':[0,1,1]}[case]
    before=observed(f,35);assert bool(before['hits'])==maps[pg]['marked']
    row={'case':case,'source':src,'source_count':note_count(f),'loads_at_sizes':maps,'before':before,'outputs':{}}
    for name,tool in [('Lean',a.cli),('C',a.upstream)]:
        target=d/(case+'-'+name)
        run([tool,'--set-rpath',sb,'--output',target,f],env=env)
        assert sha(f)==src and run([tool,'--print-rpath',target],env=env).stdout.strip()==str(sb)
        dest=target.read_bytes();final=backing(dest,pg)
        assert final['marked']==maps[pg]['marked']
        after=observed(target,35 if final['marked'] else 88)
        assert bool(after['hits'])==final['marked']
        row['outputs'][name]=dict(target=sha(target),runpath=str(sb),count=note_count(target),actual=after)
    rows.append(row)
print(json.dumps(dict(native_page=pg,tools={k:sha(v) for k,v in [('lean',a.cli),('C',a.upstream),('loader',a.loader),('libc',a.libc/'libc.so.6')]},inputs={'hidden':sha(a.world/'hidden'),'app':sha(app),'providers':base['providers']},rows=rows),indent=2))
