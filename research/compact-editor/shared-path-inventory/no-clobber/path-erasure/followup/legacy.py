"""Run current and historical package writers on a private copy of Nix libpng."""
from pathlib import Path
import gzip, hashlib, json, os, runpy, shutil, struct, subprocess, sys, tempfile
repo, old, cpp, target, *args = sys.argv[1:]
repo=Path(repo).resolve();old=Path(old).resolve();cpp=Path(cpp).resolve()
tools={'upstream':cpp}|{k:Path(p).resolve() for k,p in (a.split('=',1) for a in args)}
png=Path('/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16')
alt=Path('/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1')
env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}|{'LC_ALL':'C'}
def run(*argv,check=True,**extra):
    return subprocess.run(argv,capture_output=True,text=True,env=env|extra,check=check)
def sha(b):return hashlib.sha256(b).hexdigest()
directory=runpy.run_path(str(repo/'research/compact-editor/resolution-note/structure/replay.py'))['directory']
def collect(file):
    r=run(reader,file,pixel,check=False,LD_DEBUG='bindings')
    raw=file.read_bytes();sec=directory(raw)[2]
    note=sec.get(b'.note.nixos.ldcache')
    ds=[bytes.fromhex(line[6:]) for line in r.stdout.splitlines() if line.startswith('cache ')]
    if r.returncode==0:
        assert len(ds)==int(bool(note)) and 'pixel 112233ff' in r.stdout
        if note:
            at=note[2][4];n=struct.unpack_from('<I',raw,at+4)[0]
            assert ds==[raw[at+20:at+20+n]]
    bindings=[line.split(' [0] to ')[1].split(' [0]:')[0] for line in r.stderr.splitlines()
              if ('binding file '+str(file)+' [0] to ') in line and 'normal symbol '+chr(96)+"inflate'" in line]
    return {'sha256':sha(raw),'process_exit':r.returncode,'stdout':r.stdout.splitlines(),
            'binding':bindings,'named_cache':bool(note),
            'path_rows':[line.strip() for line in run('readelf','-dW',file).stdout.splitlines() if '(RPATH)' in line or '(RUNPATH)' in line],
            'needed':run(cpp,'--print-needed',file).stdout.splitlines()}
with tempfile.TemporaryDirectory() as root:
    t=Path(root);reader=t/'reader';pixel=t/'pixel.png'
    (t/'notes.h').write_text(runpy.run_path(str(repo/'editor/tests/resolution_note.py'))['NOTES'])
    run('cc','-O2','-I',t,repo/'research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d/png-reader.c','-ldl','-o',reader)
    pixel.write_bytes(bytes.fromhex('89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c4890000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082'))
    fresh,src,dst=[t/n for n in ['cached','legacy','out']]
    run(cpp,'--build-resolution-cache','--output',fresh,png)
    run(old,'--remove-rpath','--output',src,fresh)
    raw=src.read_bytes();ss=directory(raw)[2];original=collect(src)
    assert original['named_cache'] and not original['path_rows'] and original['process_exit']==0
    data={'tools':{k:sha(p.read_bytes()) for k,p in tools.items()},'old_writer':str(old),'old_version':run(old,'--version').stdout.strip(),
          'old_writer_sha256':sha(old.read_bytes()),'libpng':str(png),'pristine':sha(png.read_bytes()),'cached':collect(fresh),'legacy':original,'cases':{}}
    needed=original['needed']
    for op in ['--remove-rpath','--shrink-rpath']:
        for kind,late in [('only',[]),('replace',['--replace-needed','libz.so.1',str(alt)]),('nodefault',['--no-default-lib'])]:
            results=data['cases'][op+'/'+kind]={}
            for label,cmd in tools.items():
                dst.write_bytes(b'untouched')
                r=run(cmd,'--no-clobber-old-sections','--print-rpath',op,'--print-needed',*late,'--output',dst,src,check=False)
                row=results[label]={'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
                if r.returncode:
                    assert dst.read_bytes()==b'untouched' and r.stdout=='\n'+('' if label=='selected' else ''.join(v+'\n' for v in needed))
                    assert label=='selected' or label=='delete' and kind!='only'
                    row['sentinel']=True;continue
                assert label!='selected' and not(label=='delete' and kind!='only')
                assert r.stdout.splitlines()==['',*needed]
                out=collect(dst);assert out['path_rows']==[] and not out['named_cache']
                dstbytes=dst.read_bytes();out['changed_original_bytes']={}
                for sect in [b'.dynstr',b'.dynamic']:
                    off,n=ss[sect][2][4:6]
                    out['changed_original_bytes'][sect.decode()]=sum(x!=y for x,y in zip(raw[off:off+n],dstbytes[off:off+n]))
                assert out['changed_original_bytes']['.dynstr']==0
                if kind=='replace':assert len(out['binding'])==1 and Path(out['binding'][0]).samefile(alt) and out['process_exit']==0
                if kind=='nodefault':assert 'NODEFLIB' in run('readelf','-dW',dst).stdout
                row['output']=out
            for a in {'stage','compact'}.intersection(results):
                assert results[a]==results['checked']
Path(target).write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+'\n').encode(),mtime=0))
