"""Reopen real winning files and distinguish linked-pool validation from default validation."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys

def observe(sdk,tier,work,rows):
    here=Path(__file__).resolve().parent
    research=next(p for p in here.parents if p.name=='research')
    historical=research/'production-cli-parity/dual-path-provider/package-contract/all-runpaths'
    fix=historical/'independent-readers'
    files=work/'files'
    refs=runpy.run_path(str(here/'cases.py'))
    import json
    package=json.loads((refs['PARENT']['SCHEDULE'].parent/'installed-provider.json').read_text())['results']
    z=Path(package['original']['registered'])/'libz.so.1'
    families={'two':(files/'pkg/main.so','sampled'),'no':(files/'pkg/main.so','sampled'),
              'satisfied':(files/'pkg/both.so','sampled'),'prefix':(files/'prefix.so','A'*96),
              'glibc':(files/'prefix-glibc.so','A'*96),'separated':(files/'separated.so','$ORIGIN/new'),
              'installed':(z,'$ORIGIN/new')}
    env=os.environ|{'LEAN_PATH':str(tier),'PATH':str(sdk)+':'+os.environ['PATH']}
    def read(src,dest,raw):
        stdout=sp.check_output([sdk/'lean','--run',here/'Observe.lean',src,dest,raw],env=env,cwd=tier,text=True)
        return json.loads(stdout)
    def test(k):
        family=k.split('-')[0]; src,raw=families[family]
        dest=work/k/('libz.so.1' if family=='installed' else 'out.so')
        return k,read(src,dest,raw)
    with ThreadPoolExecutor(4) as pool:
        result=dict(pool.map(test,[k for k,d in rows.items() if not d['status']]))
    named=work/'named-observations'; named.mkdir()
    gen=runpy.run_path(str(fix/'fixture.py'))
    gen['generate'](named)
    sp.run([sys.executable,'-B',historical/'stored-index/wire-validity/fixtures.py',fix,named],check=True)
    b=(named/'control').read_bytes(); hdr=gen['sections'](b); _,dh,dy=hdr['.dynamic']; sy=hdr['.dynsym'][2]
    pos=next(i for i in range(dy[4],dy[4]+dy[5],16) if struct.unpack_from('<Q',b,i)[0]==29)
    for n in [29,30]:
        data=bytearray((named/str(n)).read_bytes())
        struct.pack_into('<I',data,dh+40,sy[6])
        (named/f'same{n}').write_bytes(data)
        end=dy[4]+dy[5]
        data[pos:end]=data[pos+16:end]+bytes(16)
        src=named/f'new{n}';dest=src.with_suffix('.out');src.write_bytes(data)
        sp.run([sdk/'lean','--run',tier/'TypedRun.lean','rows','bare',src,dest,'RIGIN','','0','0'],env=env,cwd=tier,check=True)
        result[f'named{n}']={'source':refs['digest'](src.read_bytes()),'output':refs['digest'](dest.read_bytes()),
                             'checks':read(src,dest,'RIGIN')}
    def present(pair):
        family,raw=pair
        source=named/family
        old=source.read_bytes()
        dest=named/(family+'-'+raw+'.ordinary')
        alternate=named/(family+'-'+raw+'.typed')
        probe=json.loads(sp.check_output([sdk/'lean','--run',here/'Offer.lean',source,alternate,raw],
                                         env=env,cwd=tier,text=True))
        def invoke(mode,path):
            cmd=[sdk/'lean','--run',tier/'TypedRun.lean',mode,'bare',source,path,raw,'','0','0']
            return sp.run(cmd,env=env,cwd=tier,capture_output=True,text=True)
        a=invoke('default',dest)
        chosen=dest.with_suffix('.chosen')
        b=invoke('rows',chosen)
        assert (a.returncode,a.stderr)==(b.returncode,b.stderr) and dest.exists()==chosen.exists()
        assert not dest.exists() or dest.read_bytes()==chosen.read_bytes()
        assert probe[0]==alternate.exists() and source.read_bytes()==old
        def outcome(path):
            if path.exists():
                return {'sha256':refs['digest'](path.read_bytes()),'checks':read(source,path,raw)}
        return family+'-'+raw,{'source':refs['digest'](old),'sourceValid':probe[1],
                                'typed':outcome(alternate),'ordinary':outcome(dest),
                                'status':a.returncode,'stderr':a.stderr}
    with ThreadPoolExecutor(4) as pool:
        result['present']=dict(pool.map(present,[(n,t) for n in ['29','same29','same30']
                                                 for t in ['value','answer','RIGIN','pkgdep.so']]))
    return result
