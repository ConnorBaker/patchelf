"""Render the single i386 source, check the enrolled readers, and boot the same output bytes."""
import argparse, hashlib, json, os, re, shutil, struct, subprocess, tempfile
from pathlib import Path
from guest_memory import windows
from layout import place

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('tools',type=Path,help='extracted arm64 Ubuntu qemu-user-static, libc6-i386-cross, binutils-i686-linux-gnu')
p.add_argument('selected',type=Path)
p.add_argument('reference',type=Path)
p.add_argument('--record',action='store_true')
p.add_argument('--lean',type=Path)
p.add_argument('--lean-path')
a=p.parse_args()
def run(cmd,**kwargs):
    return subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,**kwargs)
def sha(b):return hashlib.sha256(b).hexdigest()
qemu=a.tools/'usr/bin/qemu-i386-static'
strip=a.tools/'usr/bin/i686-linux-gnu-strip'
lib=a.tools/'usr/i686-linux-gnu/lib'
assert sha(a.selected.read_bytes())=='df2b697a96cc45859839ac0a356faf074debc77cfa5bce5f9c7170f3b544892e'
assert sha(a.reference.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
src=subprocess.check_output(['git','-C',here,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
def section(b, i):
    return struct.unpack_from('<10I',b,struct.unpack_from('<I',b,32)[0]+i*40)
def payloads(b):
    return [b[r[4]:r[4]+r[5]] for r in [section(b,i) for i in range(27,35)]]
def debug_output(f):
    return run(['readelf','--debug-dump=aranges,info,decodedline',f],check=True).stdout
report={'tools':{path.name:sha(path.read_bytes()) for path in [qemu,strip,lib/'ld-linux.so.2',lib/'libc.so.6']},'files':{}}
with tempfile.TemporaryDirectory(prefix='i386-layout-') as tmp:
    d=Path(tmp);(d/'source').write_bytes(src)
    request=['--set-rpath','$ORIGIN/libs'];abi=['--set-os-abi','linux']
    for key,editor,args,old in [
        ('grouped',a.selected,abi+request,'source'),('stage',a.selected,abi,'source'),
        ('current',a.selected,request,'stage'),('current-rpath',a.selected,['--force-rpath']+request,'stage'),('current-keep',a.selected,['--no-clobber-old-sections']+request,'stage'),
        ('upstream',a.reference,abi+request,'source'),('upstream-rpath',a.reference,abi+['--force-rpath']+request,'source'),('upstream-keep',a.reference,['--no-clobber-old-sections']+abi+request,'source')]:
        out=d/key;out.write_bytes(b'sentinel')
        r=run([editor,*args,'--output',out,d/old])
        if key=='grouped':
            assert r.returncode==1 and out.read_bytes()==b'sentinel'
            report['groupedRefusal']=r.stderr.decode().strip()
        else:assert r.returncode==0,(key,r.stderr)
    for key in ['packed','rx','rw']:
        for suffix,tag in [('',29),('-rpath',15)]:(d/(key+suffix)).write_bytes(place(src,tag=tag,owner=key))
    names=['source','packed','rx','rw','current','upstream','current-keep','upstream-keep','packed-rpath','rx-rpath','rw-rpath','current-rpath','upstream-rpath']
    prefix=d/'guest';(prefix/'lib').mkdir(parents=True)
    shutil.copy2(lib/'ld-linux.so.2',prefix/'lib')
    pkg=d/'package';(pkg/'libs').mkdir(parents=True)
    def guest(f,*options):return run([qemu,'-L',prefix,*options,f],env={'LC_ALL':'C'})
    for key in names:
        orig=d/key;orig.chmod(0o755);out=pkg/'app';shutil.copy2(orig,out)
        b=out.read_bytes()
        rec=report['files'][key]={'bytes':len(b),'sha':sha(b),'memory':windows(qemu,prefix,out)}
        holes = run(['nix-store','--dump',out],check=True).stdout
        rec['rawNARStorePaths']=len(re.findall(rb'/nix/store/[0-9abcdfghijklmnpqrsvwxyz]{32}-',holes))
        rec['rawNixHashWindows']=len(re.findall(rb'(?=([0-9abcdfghijklmnpqrsvwxyz]{32}))',holes))
        assert rec['rawNARStorePaths']==rec['rawNixHashWindows']==0
        allSections=[section(b,i) for i in range(38)]
        physical=sorted((z[4],z[4]+z[5]) for z in allSections if z[1] not in (0,8) and z[5])
        assert all(y<=a for (_,y),(a,_) in zip(physical,physical[1:])) and physical[-1][1]<=len(b)
        rec['oldPoolFilePrefix']=b[548:554].hex()
        if key in ['upstream-keep','current-keep']:
            default=(d/key.removesuffix('-keep')).read_bytes()
            rec['changedVsDefault']=sum(x!=y for x,y in zip(b,default,strict=True))
        assert payloads(b)==payloads(src) and debug_output(orig)==debug_output(d/'source')
        lint=run(['readelf','--lint','--all',out]);assert lint.returncode==0 and not lint.stderr
        dest=pkg/'libs/libc.so.6';shutil.copy2(lib/'libc.so.6',dest)
        r=guest(out)
        rec['guestStatus']=r.returncode
        if key=='source':
            assert r.returncode==127
        else:assert (r.returncode,r.stdout)==(0,b'Hello world\n')
        # A positive explicit-directory control on the original, and inspect the startup table.
        info=guest(out,'-d','page','-D',str(d/'pages.log'),'-E','LD_SHOW_AUXV=1','-E','LD_LIBRARY_PATH='+str(dest.parent))
        assert info.returncode==0
        rec['auxv']={n:v for n,v in re.findall(r'AT_(PHDR|PHNUM|ENTRY):\s+(\S+)',info.stdout.decode())}
        trace=(d/'pages.log').read_text().split('start_code')[0]
        pageRows=re.findall(r'^([0-9a-f]{8})-([0-9a-f]{8}) [0-9a-f]{8} ([-rwx]{3})$',trace,re.M)
        rec['effectivePerms']={addr:next((perm for lo,hi,perm in reversed(pageRows)
             if int(lo,16)<=int(addr,16)<int(hi,16)),None) for addr in ['08047034','08048658','08049658']}
        stripped=pkg/'stripped'
        run([strip,'-o',stripped,out],env=dict(os.environ,LD_LIBRARY_PATH=str(a.tools/'usr/lib/aarch64-linux-gnu')),check=True)
        rec['strippedBytes']=stripped.stat().st_size;rec['strippedGuest']=guest(stripped).returncode
        assert rec['strippedGuest']==r.returncode
        moved=pkg.with_name('relocated');pkg.rename(moved)
        rec['relocatedGuest']=guest(moved/'app').returncode
        assert rec['relocatedGuest']==r.returncode
        (moved/'libs/libc.so.6').unlink()
        withdrew=guest(moved/'app');rec['withdrawn']=withdrew.returncode
        assert withdrew.returncode==127 and b'libc.so.6' in withdrew.stderr
        moved.rename(pkg)
    if a.lean:
        checked=run([a.lean,'--run',here/'Checked.lean',d,*[k for k in names if k not in ['source','upstream-keep','current-keep']]],
                    env=dict(os.environ,LEAN_PATH=a.lean_path),check=True)
        print(checked.stdout.decode(),end='')
if a.record:
    (here/'results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
else:assert report==json.loads((here/'results.json').read_text())
print('Five realizations in both modes, two no-clobber comparisons, 13 packaged/stripped/moved/withdrawn guest cases.')
