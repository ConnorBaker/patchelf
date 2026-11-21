"""python3 replay.py GIT_REPO LEAN_4_29_1_BIN MATCHED_508_PREFIX GUEST_RECOVERY_KIT"""
from pathlib import Path
from hashlib import sha256
from io import BytesIO
import gzip,json,os,shutil,subprocess,sys,tarfile,tempfile
here=Path(__file__).resolve().parent
repo,sdk,tier,kit=map(lambda s:Path(s).resolve(),sys.argv[1:])
prefix='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/'
def git(rev,p):return subprocess.check_output(['git','-C',repo,'show',rev+':'+prefix+p])
def parent(n):return git('da7ebd5cb22102e3edda1c850f7dc940daa71916','ordered-add/dynamic-anchor/'+n)
records=json.loads(gzip.decompress(git('3cf37ccc6','ordered-add/original/initial508.gz')))
for m,r in records.items():
    f=tier/m.replace('.','/')
    for ext,h in {'.lean':r['source'],**r['facets']}.items():assert sha256(f.with_suffix(ext).read_bytes()).hexdigest()==h,(m,ext)
env=dict(os.environ,LEAN_PATH=str(tier),PATH=str(sdk)+':'+os.environ['PATH'])
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp);l=w/'kit/cross-i386/prefix/usr/i686-linux-gnu/lib'
    def cmd(*args,cwd=w):return subprocess.check_output(args,cwd=cwd,env=env)
    paths=['usr/bin/qemu-i386-static']+['cross-i386/prefix/usr/i686-linux-gnu/lib/'+x for x in ['ld-linux.so.2','libc.so.6','crt1.o','crti.o','crtn.o']]
    cmd(sys.executable,kit/'recover.py',w/'kit',*paths)
    hp=json.loads(git('3cdde85c47','runtime-provenance.json'))
    for p in paths:assert sha256((w/'kit'/p).read_bytes()).hexdigest()==hp[p]['sha256']
    with tarfile.open(fileobj=BytesIO(git('3cdde85c47','fixtures.tar.gz'))) as ar:
        for x in ['libfoo.so','libbar.so']:(w/x).write_bytes(ar.extractfile('lld/'+x).read())
    src=w/'client';src.write_bytes(gzip.decompress(parent('client.gz')));src.chmod(0o755)
    (w/'Read.lean').write_bytes(parent('Read.lean'));cmd(sdk/'lean',w/'Read.lean')
    cmd(sys.executable,here/'rotate.py');(w/'sparse').chmod(0o755)
    shutil.copyfile(here/'probe.c',w/'probe.c')
    cmd(sdk/'clang','--target=i386-linux-gnu','-Os','-fPIC','-DORIGINAL_VA=0x080025b0','-c','probe.c','-o','probe.o')
    cmd(sdk/'ld.lld','-m','elf_i386','-shared','-soname','probe.so','probe.o',l/'libc.so.6','-o','probe.so')
    assert cmd(sdk/'lean',here/'Observed.lean')==(here/'observed.log').read_bytes()
    assert json.loads(cmd(sys.executable,here/'grid.py'))==json.loads((here/'rotation.json').read_bytes())
    identity=w/'identity';identity.mkdir()
    source=parent('client.c').decode();tag='            show("_DYNAMIC", _DYNAMIC);';assert source.count(tag)==1
    (identity/'client.c').write_text(source.replace(tag,'            printf("anchor==PT_DYNAMIC: %u\\n", _DYNAMIC == (const Dyn *)p[i].vaddr);\n'+tag))
    cmd(sdk/'clang','--target=i386-linux-gnu','-m32','-Os','-fno-pie','-fno-asynchronous-unwind-tables','-c','client.c','-o','client.o',cwd=identity)
    cmd(sdk/'ld.lld','-m','elf_i386','--image-base=0x8000000','--dynamic-linker=/lib/ld-linux.so.2','-z','max-page-size=0x1000',l/'crt1.o',l/'crti.o','client.o',l/'libc.so.6',l/'crtn.o','-o','client',cwd=identity)
    (w/'Run.lean').write_bytes(parent('Run.lean'));assert cmd(sdk/'lean',w/'Run.lean',cwd=identity).strip()==b'0'
    assert cmd(sdk/'lean',here/'Sparse.lean',cwd=identity)==(here/'identity-layout.log').read_bytes()
    assert (identity/'selected').read_bytes()==(identity/'sparse').read_bytes()
    cmd(sys.executable,here/'rotate.py',cwd=identity)
    log=b''.join(cmd(w/'kit/usr/bin/qemu-i386-static',l/'ld-linux.so.2','--inhibit-cache','--library-path',str(w)+':'+str(l),identity/n,cwd=identity) for n in ['client','selected','stable','cycle'])
    assert log==(here/'identity.log').read_bytes()
    print('PASS 508 lower source/facets, two sparse rotations, registered observers, 32 guest probes and four C pointer identity controls')
