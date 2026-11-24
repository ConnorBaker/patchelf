"""Compare upstream, the previous editor, and joined first DEBUG through the package's consumers."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import sys, os, subprocess
sys.path.insert(0,'research/compact-editor/debug-source/first-move')
from packages import run, table
lib='libjoined.so.1'
old,new='$ORIGIN/first','$ORIGIN/other'
with TemporaryDirectory() as work:
    p=Path(work); folder=p/'pkg'; folder.mkdir()
    for name,value in [('first',17),('other',73)]:
        d=folder/name; d.mkdir()
        run('cc','-fPIC','-nostdlib','-shared','-Wl,-soname,'+lib,'-o',d/lib,'-xc','-',data=f'int value(void){{return {value};}}')
    src=folder/'package.so'
    run('cc','-shared','-fPIC','-nostdlib','-fuse-ld=bfd','-Wl,-z,now,-z,norelro,-z,separate-code,--spare-dynamic-tags=0,-rpath,'+old,'-xc','-','-x','none','-L'+str(folder/'first'),'-l:'+lib,'-o',src,data='extern int value(void); int package_status(void){return value();}')
    run('cc','research/compact-editor/resolution-note/section-owners/observe.c','-ldl','-o',p/'live')
    assert table(src.read_bytes())[4]==0 and run(p/'live',src).stdout.endswith('package 17\n')
    moved=p/'moved';folder.rename(moved);src=moved/src.name;out=moved/'result.so'
    assert len(sys.argv)==4
    for label,tool in zip(('upstream','previous','joined'),map(Path,sys.argv[1:])):
        for flags in [[],['--no-clobber-old-sections']]:
            seen=[]
            for prints in [[],['--print-rpath']]:
                out.write_bytes(b'kept')
                e=run(tool,*flags,*prints,'--set-rpath',new,'--add-debug-tag','--build-resolution-cache','--output',out,src,check=False)
                assert e.stdout==(old+'\n' if prints else '')
                body=out.read_bytes();seen.append((e.returncode,sha256(body).hexdigest()))
                if e.returncode:
                    assert body==b'kept';continue
                assert run(tool,'--print-rpath',out).stdout==new+'\n'
                assert sum(t==21 for t,v in table(body)[3])==1
                lines=run(p/'live',out).stdout.splitlines();assert lines[-1]=='package 73'
                desc=(lib+'\0?'+new+'\0\0').encode()
                assert any(desc.hex() in s.split()[-1] for s in lines if s.startswith('segment 4 '))
                provider=moved/'other'/lib; hidden=moved/'other'/'held';provider.rename(hidden)
                err=run(p/'live',out,check=False);hidden.rename(provider)
                assert err.returncode==3 and lib in err.stderr
                os.utime(out,ns=(1000000000,1000000000));run(tool,*flags,'--add-debug-tag','--build-resolution-cache',out)
                assert out.read_bytes()==body and out.stat().st_mtime_ns==1000000000
            assert seen[0]==seen[1]
            assert (seen[0][0]==0)==(label!='previous')
            print(label,flags,seen[0],e.stderr.strip(),flush=True)
