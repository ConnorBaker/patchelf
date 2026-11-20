from pathlib import Path
import os,json,subprocess,re,hashlib,argparse
cli=argparse.ArgumentParser()
for key in ('tools-and-sysroots','foreign-soname-fixtures','work'):
    cli.add_argument('--'+key,required=True,type=Path)
args=cli.parse_args()
wd=args.work.resolve()
g=args.tools_and_sysroots.resolve()
fixtures=args.foreign_soname_fixtures.resolve()
def run(cmd,**kw):return subprocess.run(cmd,capture_output=True,**kw)
def checked(cmd,**kw):return run(cmd,check=True,**kw)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
rows=json.loads((wd/'suffix-runs.json').read_text())
obs=[]
for arch,triple,abi,ldso in [('arm','arm-linux-gnueabihf','armhf','ld-linux-armhf.so.3'),('s390x','s390x-linux-gnu','s390x','ld64.so.1')]:
    qemu=g/'usr/bin'/f'qemu-{arch}-static'
    syslib=g/abi/'usr/lib'/triple
    toolroot=g/f'tools-{triple}'/'usr'
    asm=toolroot/'bin'/f'{triple}-as'
    linker=toolroot/'bin'/f'{triple}-ld'
    env=dict(os.environ,LD_LIBRARY_PATH=str(toolroot/'lib/aarch64-linux-gnu'))
    def make(name,source):
        obj=wd/(name+'.o');client=wd/name
        checked([asm,source,'-o',obj],env=env)
        checked([linker,'-rpath-link',syslib,'--dynamic-linker','/lib/'+ldso,'-o',client,obj,syslib/'libc.so.6'],env=env)
        return client
    if arch=='arm':
        handle=make('arm-handle',fixtures/'link-client/lookup-arm.s')
        version=make('arm-version',fixtures/'link-client/versions-arm.s')
    else:
        handle=version=make('s390-lookup',Path(__file__).resolve().with_name('S390Lookup.S'))
    def guest(exe,*args):return run([qemu,syslib/ldso,'--library-path',syslib,exe,*args])
    samples = [r for r in rows if r['arch']==arch and r['status']==0]
    samples += [dict(arch=arch,mode=mode,request='libz.so.1',tag='source',tool='source',argv=[None,None,str(wd/f'{arch}-{mode}-source.so'),None]) for mode in ['writable','original']]
    for r in samples:
        library=Path(r['argv'][-2]);name=r['request']
        # An external GNU ld must copy the exact name from the linking view.
        child=wd/f"{arch}-{r['mode']}-{r['tag']}-{r['tool']}.linked"
        checked([linker,'--no-as-needed','--allow-shlib-undefined','-shared','-u','zlibVersion','-o',child,library],env=env)
        needed=re.findall(r'\(NEEDED\).*\[(.*?)\]',checked(['readelf','-dW',child]).stdout.decode())
        assert needed == [name],needed
        if arch=='arm':
            got=guest(handle,library,name)
            assert got.returncode==0 and got.stdout==b'1.3.1',(r,got)
            good=guest(version,library,'ZLIB_1.2.0'); bad=guest(version,library,'ZLIB_1.2.9')
            other=guest(handle,library,'nonexistent-comparison.so')
        else:
            good=guest(handle,library,name,'ZLIB_1.2.0');bad=guest(handle,library,name,'ZLIB_1.2.9')
            other=guest(handle,library,'nonexistent-comparison.so','ZLIB_1.2.0')
        assert (good.returncode,bad.returncode,other.returncode)==(14,92,23),(r,good,bad,other)
        obs.append(dict(arch=arch,mode=r['mode'],tag=r['tag'],tool=r['tool'],needed=needed,zlibVersion='1.3.1',dlvsymGood=14,dlvsymWrong=92,wrongHandle=23,elf=sha(library),guest=sha(handle),versionGuest=sha(version),linker=sha(linker),qemu=sha(qemu),loader=sha(syslib/ldso),libc=sha(syslib/'libc.so.6')))
(wd/'guest-suffix.json').write_text(json.dumps(obs,indent=2)+'\n')
print('passed',len(obs),'distinct foreign input-output worlds')
