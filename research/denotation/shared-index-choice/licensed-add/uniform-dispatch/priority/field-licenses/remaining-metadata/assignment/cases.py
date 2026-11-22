"""Compare the actual ordinary command on each separately registered PT_DYNAMIC field."""
import argparse, hashlib, json, os, runpy, shutil, struct, subprocess as sp, sys, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
PRIOR=HERE.parents[2]
BASE=runpy.run_path(str(HERE.parent/'replay.py'))
sha=lambda b:hashlib.sha256(b).hexdigest()
def payload_watch(src):
    data=BASE['move'](src,32)
    sections=BASE['g']['FIX']['sections'](data)
    idx=sections['.comment'][0]
    sht=struct.unpack_from('<Q',data,40)[0]
    address=0x1fc78
    struct.pack_into('<Q',data,sht+idx*64+16,address)
    for name in ['.dynsym','.symtab']:
        tab=sections[name][2]
        names=next(h[4] for n,_,h in sections.values() if n==tab[6])
        for i in range(tab[4],tab[4]+tab[5],tab[9]):
            off=names+struct.unpack_from('<I',data,i)[0]
            if data[off:data.index(0,off)]==b'watch':
                struct.pack_into('<Q',data,i+8,address)
                break
        else:
            raise ValueError('missing watch symbol')
    return data

def test(lean,lib,src,provider,w):
    env=os.environ|{'LEAN_PATH':str(lib)}
    shutil.copyfile(provider,w/'libpkgdep.so')
    (w/'Main.lean').write_text('import Patchelf.Main\n')
    def invoke(inp,out,arg):
        out.write_bytes(b'sentinel');stamp=out.stat()
        before=inp.read_bytes()
        p=sp.run([lean,'--run',w/'Main.lean','--add-rpath',arg,'--output',out,inp],env=env,text=True,capture_output=True)
        assert inp.read_bytes()==before and not p.stdout
        result={'status':p.returncode,'stderr':p.stderr.strip(),'sha':sha(out.read_bytes())}
        if p.returncode:
            assert out.read_bytes()==b'sentinel' and stamp.st_mtime_ns==out.stat().st_mtime_ns and stamp.st_mode==out.stat().st_mode
        return result
    def inspect(inp,out,addr,arg):
        b=out.read_bytes();f=BASE['g']['FIX']['sections'](b)['.dynamic'][2]
        ph=next(struct.unpack_from('<IIQQQQQQ',b,64+i*56) for i in range(struct.unpack_from('<H',b,56)[0]) if struct.unpack_from('<I',b,64+i*56)[0]==2)
        rw=next(struct.unpack_from('<IIQQQQQQ',b,64+i*56) for i in range(struct.unpack_from('<H',b,56)[0]) if struct.unpack_from('<II',b,64+i*56)==(1,6))
        assert ph[2]==f[4] and ph[3]==f[3] and ph[5]==ph[6]==f[5]
        assert ph[2]+ph[5]<=len(b) and rw[2]<=ph[2] and ph[2]+ph[5]<=rw[2]+rw[5] and ph[3]-rw[3]==ph[2]-rw[2]
        rows=next(i for i in range(0,f[5],16) if struct.unpack_from('<Q',b,f[4]+i)[0]==0)+16
        live=sp.check_output([sys.executable,'-IS',PRIOR/'live.py',out,str(addr)],text=True).strip()
        roots=sp.check_output([lean,'--run',PRIOR/'normal-native-6ea77debd/Roots.lean',f'{inp.name}={out.name}'],cwd=w,env=env,text=True)
        srcs=BASE['g']['FIX']['sections'](inp.read_bytes())['.dynamic'][2]
        checks=sp.check_output([lean,'--run',HERE/'Check.lean',inp,out,arg],text=True,env=env).strip()
        return dict(checks=checks,offset=ph[2],extent=ph[5],through_stop=rows,
                    tail=b[f[4]+rows:f[4]+f[5]].hex(),old_tail=inp.read_bytes()[srcs[4]+rows:srcs[4]+srcs[5]].hex(),
                    live=live,roots=roots.strip())
    out={}
    for label,addr in [('dynamic_offset',184),('dynamic_vaddr',192),('dynamic_paddr',200),('dynamic_filesz',208),('dynamic_memsz',216),('marked_slack',208),('payload_watch',32)]:
        inp=w/(label+'.src');dest=w/(label+'.one');again=w/(label+'.two')
        data=payload_watch(src.read_bytes()) if label=='payload_watch' else BASE['move'](src.read_bytes(),addr)
        if label=='marked_slack':
            f=BASE['g']['FIX']['sections'](data)['.dynamic'][2]
            assert f[5]>=224 and all(c==0 for c in data[f[4]+208:f[4]+224])
            data[f[4]+216:f[4]+224]=b'ELFslack'
        inp.write_bytes(data)
        r=invoke(inp,dest,'x');out[label]=dict(source=sha(data),original_live=sp.check_output([sys.executable,'-IS',PRIOR/'live.py',inp,str(addr)],text=True).strip(),first=r)
        if r['status']==0:
            r.update(inspect(inp,dest,addr,'x'));r2=invoke(dest,again,'y');out[label]['repeat']=r2
            if r2['status']==0:r2.update(inspect(dest,again,addr,'y'))
        print(label,r['status'],r.get('offset'),r.get('extent'),out[label].get('repeat',{}).get('status'),file=sys.stderr,flush=True)
    return out
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for k in ['lean','lib','src','provider']:a.add_argument(k,type=lambda t:Path(t).resolve())
    v=a.parse_args()
    with tempfile.TemporaryDirectory() as d:
        print(json.dumps(test(v.lean,v.lib,v.src,v.provider,Path(d)),indent=2))
