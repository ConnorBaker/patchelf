"""Exercise the old-offset DSO and filewise publication on a relocated provider pair."""
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def run(tool, *args):
    return subprocess.run([tool, *args], capture_output=True)

def check(root, cpp, selected, candidate, d, shared=False):
    here = root / 'research/compact-editor/shared-path-inventory/no-clobber'
    anchors = load('anchors', here/'replay.py')
    provider = load('provider', here/'nonresident-runpath/package-review/check.py')
    flag = '--no-clobber-old-sections'
    src = d/'self.so'
    offsets = anchors.build(src)
    original = src.read_bytes()
    assert anchors.guest(src,offsets)[1] == 1
    bare={}
    for name,tool,flags in [('upstream',cpp,[]),('upstream-flag',cpp,[flag]),('selected',selected,[]),
                            ('candidate',candidate,[]),('candidate-flag',candidate,[flag])]:
        for typ,opts,request,old in [
            ('interp',['--set-interpreter','/new/ld'],'--print-interpreter',b'/old/ld'),
            ('short',['--set-rpath','/q'],'--print-rpath',b'/old/search'),
            ('growth',['--set-rpath',anchors.LONG],'--print-rpath',b'/old/search'),
            ('joint',['--set-interpreter','/new/ld','--set-rpath',anchors.LONG],'--print-interpreter',b'/old/ld')]:
            images=[]
            for print_ in (False,True):
                dest=d/'anchor-out.so'; dest.write_bytes(b'sentinel')
                r=run(tool,*flags,*([request] if print_ else []),*opts,'--output',dest,src)
                if r.returncode:
                    print(name,typ,'refused',r.stderr.decode().strip(),flush=True)
                    assert dest.read_bytes()==b'sentinel'
                    continue
                assert r.stdout==(old+b'\n' if print_ else b'')
                pieces,status=anchors.guest(dest,offsets)
                assert run(tool,request,dest).stdout==os.fsencode(opts[1])+b'\n'
                if typ=='joint': assert run(tool,'--print-rpath',dest).stdout==os.fsencode(anchors.LONG)+b'\n'
                images.append(dest.read_bytes())
            if images:
                assert len(images)==2 and images[0]==images[1]
                if name=='selected': bare[typ]=images[0]
                if name=='candidate': assert images[0]==bare[typ]
                print(name,typ,'running',status,'old',tuple(p.hex() for p in pieces),'source/elected interp',offsets[-1],anchors.origins(dest)[-1],flush=True)
                if name=='candidate-flag':
                    assert status==1 and pieces[0]==anchors.SONAME and pieces[-1]==anchors.INTERP
            else:
                assert name=='candidate-flag'
    # C++ counts string references in physical rows beyond the first DT_NULL.
    pool,size,_=anchors.origins(src)
    dynamic=next(row for row in anchors.sections(original)[2] if row[1]==6)
    rows=range(dynamic[4],dynamic[4]+dynamic[5],16)
    null=next(i for i in rows if struct.unpack_from('<Q',original,i)[0]==0)
    assert null+32<=dynamic[4]+dynamic[5]
    qrow=next(i for i in rows if struct.unpack_from('<Q',original,i)[0] in (15,29))
    pathindex=struct.unpack_from('<Q',original,qrow+8)[0]
    srcSoname=original.index(anchors.SONAME,pool,pool+size)-pool
    active=next(i for i in rows if struct.unpack_from('<Q',original,i)[0]==14)
    for label,site,index in [('active',active,pathindex+1),('dormant',null+16,pathindex+1),
                            ('unrelated',null+16,srcSoname)]:
        raw=bytearray(original)
        struct.pack_into('<QQ',raw,site,14 if label=='active' else 1,index)
        alt=d/'neighbor.so';alt.write_bytes(raw)
        assert anchors.guest(alt,offsets)[1]==1
        for tool in [cpp,candidate]:
            out=d/'result.so';out.write_bytes(b'sentinel')
            q=run(tool,flag,'--print-rpath','--set-rpath',anchors.LONG,'--output',out,alt)
            assert q.stdout==b'/old/search\n'
            if tool==candidate and label!='unrelated' and not shared:
                assert q.returncode and b'unsupported old search path storage' in q.stderr and out.read_bytes()==b'sentinel'
                print(label,'shared candidate refused before publication')
            else:
                assert q.returncode==0 and run(tool,'--print-rpath',out).stdout==os.fsencode(anchors.LONG)+b'\n'
                pieces,status=anchors.guest(out,offsets)
                assert status==1 and pieces[1]==(anchors.PATH if label!='unrelated' else b'X'*11+b'\0')
                print(label,('C++' if tool==cpp else 'candidate'),'published; original path',pieces[1].hex())
    out=d/'result.so';out.write_bytes(b'sentinel');out.chmod(0o640);os.utime(out,ns=(provider.STAMP,provider.STAMP))
    q=run(candidate,flag,'--print-interpreter','--set-interpreter','/new/ld','--print-rpath',
          '--set-rpath','/q','--add-debug-tag','--output',out,src)
    assert q.returncode and q.stdout==b'/old/ld\n/old/search\n'
    assert (out.read_bytes(),out.stat().st_mtime_ns,out.stat().st_mode & 0o777)==(b'sentinel',provider.STAMP,0o640)
    print('late changed DEBUG refused after both earlier prints; destination bytes, mode and time retained')
    for tool in [cpp,candidate]:
        out=d/'result.so'
        q=run(tool,flag,'--print-os-abi','--set-os-abi','Linux','--output',out,src)
        assert not q.returncode and q.stdout==b'System V\n'
        b=out.read_bytes()
        assert b==original[:7]+b'\x03'+original[8:] and run(tool,'--print-os-abi',out).stdout==b'Linux\n'
        assert anchors.guest(out,offsets)[1]==1
    print('ABI+query published exactly byte 7 on both commands; original package readings survived')
    assert src.read_bytes()==original
    p=d/'pkg';p.mkdir()
    provider.fixture(p)
    originals={n:(p/n).read_bytes() for n in ['resident','absent']}
    start=lambda file:int(subprocess.check_output([p/'probe',file],cwd='/'))
    for name,tool in [('upstream',cpp),('candidate',candidate)]:
        for order in [('resident','absent'),('absent','resident')]:
            for n,b in originals.items():
                (p/n).write_bytes(b);os.utime(p/n,ns=(provider.STAMP,provider.STAMP))
            q=run(tool,flag,'--print-rpath','--set-rpath',provider.NEW,*[p/n for n in order])
            p=p.rename(d/'relocated')
            actual=[start(p/n) for n in order]
            prints=q.stdout.decode().splitlines()
            assert (not q.returncode and actual==[29,29]) if name=='upstream' else (q.returncode and actual==([29,17] if order[0]=='resident' else [17,17]))
            assert prints==[provider.OLD if n=='resident' else '' for n in (order if not q.returncode or order[0]=='resident' else order[:1])]
            for n,v in zip(order,actual):
                assert ((p/n).stat().st_mtime_ns!=provider.STAMP)==(v!=17)
                if v==17: assert (p/n).read_bytes()==originals[n]
            print(name,order,'rc',q.returncode,'printed',prints,'called',actual)
            p=p.rename(d/'pkg')
    for n,b in originals.items(): (p/n).write_bytes(b);os.utime(p/n,ns=(provider.STAMP,provider.STAMP))
    for args in [[],['--print-rpath'],['--set-rpath',provider.OLD]]:
        r=run(candidate,flag,*args,p/'resident')
        assert r.returncode==0 and (p/'resident').stat().st_mtime_ns==provider.STAMP and (p/'resident').read_bytes()==originals['resident']
    dest=p/'sentinel';dest.write_bytes(b'sentinel');dest.chmod(0o640)
    q=run(candidate,flag,'--print-interpreter','--set-soname','newly.so','--output',dest,src)
    assert q.returncode and q.stdout==b'/old/ld\n' and dest.read_bytes()==b'sentinel'
    q=run(candidate,flag,'--set-soname','newly.so','--output',dest,p/'resident')
    assert q.returncode and dest.read_bytes()==b'sentinel'
    q=run(candidate,flag,'--print-rpath','--output',dest,p/'resident')
    assert not q.returncode and dest.read_bytes()==originals['resident'] and dest.stat().st_mode & 0o777==0o640
    print('pure query, identical SET, explicit 0640 copy and refused changed/first SONAME verified')
if __name__=='__main__':
    sys.dont_write_bytecode=True
    with TemporaryDirectory() as tmp:
        check(*map(lambda s:Path(s).resolve(),sys.argv[1:]),Path(tmp))
