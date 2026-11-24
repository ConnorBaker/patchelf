"""Compare flagged cache publication on installed GNU files and a relocatable versioned library."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys

repo, old, candidate, cpp, work = (Path(s).resolve() for s in sys.argv[1:6])
mod = repo / 'research/compact-editor/resolution-note'
directory = runpy.run_path(str(mod/'structure/replay.py'))['directory']
zlib = Path('/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1')
hello = Path('/nix/store/hwrycgha80xa6n743pfqa3s1wn4bakx7-hello-2.12.3/bin/hello')
note = b'.note.nixos.ldcache'
keep = '--no-clobber-old-sections'
build = '--build-resolution-cache'
tools = {'previous': old, 'candidate': candidate, 'upstream': cpp}
if len(sys.argv)>6:
    tools['snapshot']=Path(sys.argv[6]).resolve()
work.mkdir()
os.chdir(work)
env = os.environ.copy()
for key in ('LD_PRELOAD', 'LD_LIBRARY_PATH', 'LD_AUDIT', 'PATCHELF_DEBUG'):
    env.pop(key, None)
env['LC_ALL'] = 'C'
sha = lambda b: hashlib.sha256(b).hexdigest()
run = lambda args, check=True, extra={}: subprocess.run(args, env=env | extra, check=check, capture_output=True)
results = {'tools': {name:sha(tool.read_bytes()) for name,tool in tools.items()}, 'cases':{},'inputs':{}}
src = Path(__file__).resolve().with_name('Observe.c')
inc = mod/'section-owners'
run(['cc', '-O2','-I',inc,src,'-ldl','-o','live'])
run(['cc','-shared','-fPIC','-DPACKAGE_PRELOAD','-I',inc,src,'-ldl','-o','preload.so'])
def observe(file, executable):
    p = run([file], extra={'LD_PRELOAD': str(work/'preload.so')}) if executable else run([work/'live',file])
    return p.stdout.decode().splitlines()

def named(file):
    data=file.read_bytes()
    _,_,ns=directory(data)
    if note not in ns: return None
    s=ns[note][2]
    raw=data[s[4]:s[4]+s[5]]
    n,sz,t=struct.unpack_from('<III',raw)
    assert (n,t,raw[12:18])==(6,0x63a86cb6,b'NixOS\0')
    return raw[20:20+sz]

def snapshot(data, out):
    head,_,rows=directory(data)
    final=out.read_bytes()
    new_head,_,fresh=directory(final)
    assert len(rows)==head[11] and len(fresh)==new_head[11]
    windows={}
    for name,(_,_,row) in rows.items():
        if row[1] in (0,8) or not row[5]: continue
        before=data[row[4]:row[4]+row[5]]
        after=final[row[4]:row[4]+row[5]]
        assert len(before)==len(after)==row[5]
        active=fresh[name][2] if name in fresh else None
        value=final[active[4]:active[4]+active[5]] if active else b''
        windows[name.decode()]=[row[4],row[5],active[4] if active else None,active[5] if active else None,
                                sha(before),sha(after),sha(value),sum(x!=y for x,y in zip(before,after)),
                                after.count(90)-before.count(90)]
    return windows

def process(p):
    return dict(rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode())
def case(key,source,executable,flags,ed, argv):
    data=source.read_bytes(); dst=work/'dest'
    dst.write_bytes(b'keep');dst.chmod(0o755)
    os.utime(dst,ns=(1000000000,1000000000))
    p=run([ed,*flags,*argv,'--output',dst,source],False)
    assert source.read_bytes()==data
    rec=process(p)|{'source':sha(data),'output':sha(dst.read_bytes())}
    if p.returncode:
        assert dst.read_bytes()==b'keep' and dst.stat().st_mtime_ns==1000000000
    else:
        desc=named(dst)
        rec.update(live=observe(dst,executable),descriptor=desc.hex() if desc else None,
                   path=run([ed,'--print-rpath',dst]).stdout.decode().strip(),windows=snapshot(data,dst))
        if desc:
            assert sum(desc.hex() in l for l in rec['live'] if l.startswith('segment 4 '))==1
    results['cases'][key]=rec
    return p.returncode,dst.read_bytes()

def package():
    for sub,val in [('first',17),('second',73)]:
        (work/sub).mkdir()
        (work/'provider.c').write_text(f'int supply(void) {{ return {val}; }}\n')
        (work/'version.map').write_text('PKG_1 { global: supply; local: *; };\n')
        run(['cc','-shared','-nostdlib','-fPIC','provider.c','-Wl,-soname,libsource.so.1,--version-script=version.map','-o',work/sub/'libsource.so.1'])
    (work/'package.c').write_text('extern int supply(void); int package_status(void) { return supply(); }\n')
    run(['cc','-shared','-nostdlib','-fPIC','package.c','-Wl,--build-id=sha1,-rpath,$ORIGIN/first',
         '-Lfirst','-l:libsource.so.1','-o','gnu.so'])
    (work/'label').write_bytes(b'local packaging identity\0\x12\x34')
    run(['objcopy','--add-section','.package.provenance=label','gnu.so','provenance.so'])
package()
for name,file,exe,new in [('zlib',zlib,False,'$ORIGIN/private'),('hello',hello,True,'$ORIGIN/lib'),('gnu',work/'provenance.so',False,'$ORIGIN/second')]:
    results['inputs'][name]={'sha256':sha(file.read_bytes()), 'live':observe(file,exe)}
    print(name, results['inputs'][name]['live'][-1], flush=True)
    for label,ed in tools.items():
        oldpath=run([ed,'--print-rpath',file]).stdout
        for changes,flags in [('build',[]),('path-build',['--set-rpath',new])]:
            # Query output must come from the input even when that invocation changes its path.
            for modifier,opts in [('bare',[]),('kept',[keep])]:
                k=f'{name}/{label}/{changes}/{modifier}'
                s,raw=case(k,file,exe,opts+flags,ed,[build])
                sp,printed=case(k+'/printed',file,exe,opts+flags,ed,['--print-rpath',build])
                assert s==sp and printed==raw and results['cases'][k+'/printed']['stdout']==oldpath.decode()
                assert bool(s)==(label=='previous' and modifier=='kept')
                if not s:
                    assert named(work/'dest') is not None
                    if name=='gnu':
                        expected=73 if changes=='path-build' else 17
                        assert f'package {expected}' in results['cases'][k]['live']
                        assert (work/'label').read_bytes()==bytes.fromhex('6c6f63616c207061636b6167696e67206964656e74697479001234')
                        win=results['cases'][k]['windows']['.package.provenance'];assert win[4]==win[6]
                    # Recheck in place. A matching cache does not cause another write.
                    dest=work/'dest';os.utime(dest, ns=(1000000000,1000000000))
                    repeat=run([ed,*opts,build,dest],False)
                    rec=results['cases'][k]; rec['repeat']=process(repeat)|{'mtime':dest.stat().st_mtime_ns,'output':sha(dest.read_bytes())}
                    assert repeat.returncode==0 and dest.read_bytes()==raw and dest.stat().st_mtime_ns==1000000000
                if exe and not s:
                    greeting=run([work/'dest']); assert greeting.stdout==run([hello]).stdout==b'Hello, world!\n'
                    results['cases'][k]['uninstrumented']=process(greeting)
                if name=='gnu' and changes=='path-build' and modifier=='kept' and not s:
                    moved=work/'moved'; moved.mkdir(exist_ok=True)
                    shutil.copytree(work/'second',moved/'second',dirs_exist_ok=True)
                    pkg=moved/'request.so'; pkg.write_bytes(raw)
                    assert observe(pkg,False)[-1]=='package 73'
                    prov=moved/'second/libsource.so.1'; prov.rename(moved/'absent')
                    gone=run([work/'live',pkg],False); assert gone.returncode==3 and b'libsource.so.1' in gone.stderr
                    results['cases'][k]['relocated']=dict(before_withdrawal=73,without_provider=process(gone))
                print(k,s,flush=True)
    # Compare cache publication with the bytes consumed immediately before BUILD.
    for label,ed in tools.items():
        stage=work/('just-set-'+name+'-'+label)
        run([ed,keep,'--set-rpath',new,'--output',stage,file])
        rc,out=case(name+'/'+label+'/after-set',stage,exe,[keep],ed,[build])
        joint=results['cases'][name+'/'+label+'/path-build/kept']
        assert rc==joint['rc']
        if rc==0:
            assert named(work/'dest').hex()==joint['descriptor']
            if label=='candidate':
                assert all(w[4]==w[5] for w in results['cases'][name+'/'+label+'/after-set']['windows'].values())
for label,ed in tools.items():
    # Isolate the intermediate phase on a cache-bearing package.
    marked_src=work/(label+'-cached')
    gnu=work/'provenance.so'
    run([ed,build,'--output',marked_src,gnu])
    before_desc=named(marked_src)
    assert before_desc and b'first' in before_desc
    c=label+'/replace-existing'
    rc,b=case(c,marked_src,False,[keep,'--set-rpath','$ORIGIN/second'],ed,[build])
    assert bool(rc)==(label=='previous')
    if rc==0:
        n=named(work/'dest');assert n and b'second' in n and b'first' not in n and observe(work/'dest',False)[-1]=='package 73'
# Rename only the section in its ordinary section-name table. The mapped record stays live.
gnu=work/'provenance.so'
run([candidate,build,'--output','published',gnu])
data=(work/'published').read_bytes()
h,_,rows=directory(data)
shstr=struct.unpack_from('<II4QII2Q', data, h[5]+64*h[12])
namepos=shstr[4]+rows[note][2][0]
assert data[namepos:namepos+len(note)+1]==note+b'\0'
(work/'runtime-only').write_bytes(data[:namepos]+b'.note.other.ldcache'+data[namepos+len(note):])
marked=work/'runtime-only'
seen=observe(marked,False)
results['inputs']['runtime-only']={'sha256':sha(marked.read_bytes()),'named':None,'live':seen}
assert named(marked) is None and any(b'libsource.so.1'.hex() in l for l in seen) and seen[-1]=='package 17'
for label,ed in tools.items():
    for opt,flags in [('kept',[keep]),('bare',[])]:
        rc,_=case('runtime-only/'+label+'/'+opt,marked,False,flags,ed,[build]); assert rc
# A changed ADD_DEBUG and a changed rename are independent phases. Both remain protected.
(work/'rename.map').write_text('package_status new_status\n')
for suffix,extra in [('debug',['--add-debug-tag']),('rename',['--rename-dynamic-symbols','rename.map'])]:
    for label,ed in tools.items():
        if label=='upstream': continue
        for both,flags in [('only',extra),('cache',extra+[build])]:
            rc,_=case('isolated/'+label+'/'+suffix+'/'+both,gnu,False,[keep],ed,flags); assert rc
(work/'identity.map').write_text('package_status package_status\n')
for label,ed in tools.items():
    for key,source,exe,extra in [('present-debug',hello,True,['--add-debug-tag']),
                                 ('identity-rename',gnu,False,['--rename-dynamic-symbols','identity.map'])]:
        r,out=case('unchanged/'+label+'/'+key,source,exe,[keep],ed,extra+[build])
        b=results['cases'][('hello' if exe else 'gnu')+'/'+label+'/build/kept']
        if label=='candidate':
            assert r==0 and sha(out)==b['output']
        if label=='previous':
            assert r==1 and b['rc']==1
if 'snapshot' in tools:
    paired=0
    for key,rec in results['cases'].items():
        parts=key.split('/')
        if 'snapshot' not in parts: continue
        other=results['cases']['/'.join('candidate' if p=='snapshot' else p for p in parts)]
        assert rec==other,(key,sorted(k for k in rec if rec[k]!=other.get(k)))
        paired+=1
    results['paired_candidate_comparisons']=paired
(work/'results.json.gz').write_bytes(gzip.compress((json.dumps(results,sort_keys=True,indent=2)+'\n').encode(),mtime=0))
