"""Observe two path realizations on the pinned crossed i386 package."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
for name in ('repo','lean','interfaces','qemu','loader'):
    parser.add_argument('--'+name,type=Path,required=True)
args=parser.parse_args()
here=Path(__file__).resolve().parent
digest=lambda data: hashlib.sha256(data).hexdigest()
archive='7cbfc816fe0e4441d53f39149a01c780f62cddaf:research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
kit=subprocess.check_output(['git','-C',args.repo,'show',archive])
with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp)
    with tarfile.open(fileobj=io.BytesIO(kit)) as tar:
        one,old,new=(tar.extractfile(n).read() for n in ('one','old.so','both.so'))
    assert digest(one)=='654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3'
    src=one.replace(b'$ORIGIN/a\0',b'$ORIGIN/b\0')
    assert digest(src)=='c9a834d5edea054edaf273129ac5adecee31fbf0062ea3f48cbc79620759c445'
    u32=lambda b,i: struct.unpack_from('<I',b,i)[0]
    sh=u32(src,32)
    row=lambda i: struct.unpack_from('<10I',src,sh+40*i)
    file=lambda i: row(i)[4]
    assert (row(5)[1],row(5)[6],file(1),row(12)[1],row(12)[6],file(13))==(11,1,0x1000,2,13,0x5000)
    static=file(12)+7*row(12)[9]
    dynamic=file(5)+row(5)[9]
    assert u32(src,static)==29 and u32(src,dynamic)==1
    for label,field,idx,licenses,roles in [
        ('genuine',static,29,(1,0,1,1),(1,1)),
        ('terminator',static,30,(1,1,1,1),(1,1)),
        ('slot31',static,31,(1,1,1,0),(1,1)),
        ('after-slot',static,41,(1,1,1,1),(1,1)),
        ('dynamic',dynamic,29,(0,0,1,1),(0,1))]:
        d=t/label; d.mkdir()
        source=bytearray(src)
        struct.pack_into('<I',source,field,idx)
        (d/'in').write_bytes(source)
        cmd=[args.lean,'--run',here/'Probe.lean',d/'in',d]
        lines=subprocess.check_output(cmd,env=dict(os.environ,LEAN_PATH=str(args.interfaces.resolve())),text=True).splitlines()
        assert tuple(l.endswith('licensed=true') for l in lines[2:])==licenses, lines
        assert tuple(l.endswith('roles=true') for l in lines[:2])==roles, lines
        assert all('paths=true objects=true' in l for l in lines[:2])
        print(label,*lines,sep='\n')
        tables=[]
        for output in ('in','direct','separate'):
            names=subprocess.check_output(['readelf','-Ws',d/output],text=True)
            tables.append(names)
            static7=[l for l in names.splitlines() if l.split()[:1]==['7:']][-1]
            print(output,'symbol7',static7.strip())
        expected = {'genuine':(False,True),'terminator':(True,True),'slot31':(True,False),
                    'after-slot':(True,True),'dynamic':(False,False)}[label]
        assert (tables[0]==tables[1],tables[0]==tables[2])==expected
    sep=t/'genuine/separate'
    assert digest(sep.read_bytes())=='75e7f7b64aa885331256e9206fa62b8f21dabd999bb9c5c048e871120db164bb'
    assert digest((t/'genuine/direct').read_bytes())=='6adf682c92db143f01fd842267934de4ffacf804ac0cbacf13a93cf4559d8e46'
    app=t/'app'; shutil.copy(sep,app); app.chmod(0o755)
    (t/'guest/lib').mkdir(parents=True); shutil.copy(args.loader,t/'guest/lib/ld-linux.so.2')
    (t/'a').mkdir(); orig=t/'a/libchoice.so'; requested=t/'a/VER_2'
    for label,provideOld,provideNew,want in [('both',True,True,88),('new-only',False,True,88),('old-only',True,False,127)]:
        for path,data,enabled in [(orig,old,provideOld),(requested,new,provideNew)]:
            path.unlink(missing_ok=True)
            if enabled: path.write_bytes(data)
        for eager in (False,True):
            p=subprocess.run([args.qemu,'-L',t/'guest',*(['-E','LD_BIND_NOW=1'] if eager else []),app],
                env={k:v for k,v in os.environ.items() if not k.startswith(('LD_','QEMU_'))},capture_output=True)
            assert p.returncode==want,(label,eager,p.stderr)
            print('guest',label,'eager' if eager else 'lazy',p.returncode)
