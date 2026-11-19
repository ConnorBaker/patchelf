#!/bin/sh -eu
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import hashlib, os, pathlib, shutil, struct, subprocess, tempfile

lean = os.path.abspath(os.environ['PATCHELF_BIN'])
cpp = os.environ.get('PATCHELF_C_BIN')
if cpp and not os.path.isfile(cpp): cpp = None
if cpp: cpp = os.path.abspath(cpp)

def run(exe, args, ok=True):
    p = subprocess.run([exe, *map(str,args)], capture_output=True)
    assert (p.returncode == 0) == ok, (exe, args, p.returncode, p.stderr.decode(errors='replace'))
    return p

class Elf:
    def __init__(self, data):
        self.data = data
        self.h = struct.unpack_from('<16sHHIQQQIHHHHHH', data)
        self.sh = [struct.unpack_from('<IIQQQQIIQQ', data, self.h[6]+64*i) for i in range(self.h[12])]
        self.ph = [struct.unpack_from('<IIQQQQQQ', data, self.h[5]+56*i) for i in range(self.h[10])]
        names = self.sh[self.h[13]]
        self.names = data[names[4]:names[4]+names[5]]
    def named(self, name):
        return next((s for s in self.sh if self.names[s[0]:].split(b'\0',1)[0] == name), None)
    def descriptor(self):
        note = self.named(b'.note.nixos.ldcache')
        if note is None: return None
        off, size = note[4:6]
        namesz, descsz, kind = struct.unpack_from('<III', self.data, off)
        assert kind == 0x63a86cb6 and self.data[off+12:off+12+namesz] == b'NixOS\0'
        assert note[1] == 7 and note[2] & 2 and note[8] == 4
        assert any(p[0] == 4 and p[2] <= off and off+size <= p[2]+p[5] for p in self.ph)
        assert any(p[0] == 1 and p[2] <= off and off+size <= p[2]+p[5] and p[1] & 4 for p in self.ph)
        start = off+12+(namesz+3)//4*4
        return self.data[start:start+descsz]
    def dynamic(self):
        dyn = self.named(b'.dynamic')
        rows=[]
        for off in range(dyn[4],dyn[4]+dyn[5],16):
            tag,val=struct.unpack_from('<QQ',self.data,off)
            if tag == 0: break
            rows.append((tag,val,off))
        return rows

with tempfile.TemporaryDirectory(prefix='patchelf-cache-') as work:
    root=pathlib.Path(work)
    libs=root/'libs'; libs.mkdir()
    for name in ['libfoo.so','libc.so.6']:
        (libs/name).write_bytes(b'readable candidate; cache building does not parse ELF')
    src=root/'base'
    # libc is the actual dependency; its fake cache candidate is never loaded
    # by these controls, whose sources retain a separate run path per case.
    p=subprocess.run([os.environ.get('CC','cc'),'-x','c','-','-o',src,
                      '-Wl,--spare-dynamic-tags=32','-Wl,-rpath,'+'X'*1800],
                     input=b'#include <stdio.h>\nint main(void){return puts("cache-ok") < 0;}\n',capture_output=True)
    assert p.returncode == 0, p.stderr
    base=src.read_bytes()
    if base[:6] != b'\x7fELF\2\1': raise SystemExit(77)
    view=Elf(base); pool=view.named(b'.dynstr')
    pathoff=next(value for tag,value,_ in view.dynamic() if tag == 29)
    def source(path, name, edits=None):
        image=bytearray(base)
        at=pool[4]+pathoff
        encoded=path.encode()+b'\0'
        assert len(encoded) <= 1801
        image[at:at+1801]=encoded+b'\0'*(1801-len(encoded))
        if edits: edits(image,Elf(image))
        out=root/name;out.write_bytes(image);out.chmod(0o755)
        return out
    def desc(path, needed=(b'libc.so.6',)):
        parts=[]
        for lib in sorted(set(needed)):
            values=[]
            for directory in path.split(':') if path else []:
                d=pathlib.Path(directory)
                hint=not directory or not directory.startswith('/') or '$' in directory or not d.is_dir() or not os.access(d,os.X_OK) or (d/'glibc-hwcaps').exists()
                for occurrence in needed:
                    if occurrence != lib or b'/' in lib: continue
                    if hint: values.append('?'+directory)
                    elif os.access(d/lib.decode(),os.R_OK): values.append('='+directory+'/'+lib.decode())
            if values: parts += [lib,':'.join(values).encode()]
        return b'\0'.join(parts)+b'\0\0' if parts else None
    tools=[lean]+([cpp] if cpp else [])
    cases=['$ORIGIN/lib',f':{libs}:',f'relative:{libs}:{root/"missing"}',str(libs),str(root/'empty')]
    (root/'empty').mkdir()
    hw=root/'hw';(hw/'glibc-hwcaps').mkdir(parents=True);(hw/'libc.so.6').write_text('readable')
    cases.append(str(hw))
    checked=0
    for index,path in enumerate(cases):
        fixture=source(path,f'case-{index}.input')
        original=fixture.read_bytes()
        expected=desc(path)
        for n,tool in enumerate(tools):
            output=root/f'case-{index}.{n}.output'
            result=run(tool,['--build-resolution-cache','--output',output,fixture])
            data=output.read_bytes()
            assert Elf(data).descriptor() == expected,(path,tool)
            if expected is None: assert b'no cache written' in result.stderr
            else:
                assert not result.stderr, result.stderr
                # Re-running is a true byte no-op, not a second note.
                run(tool,['--build-resolution-cache',output])
                assert output.read_bytes() == data
                output.chmod(0o755)
                if '$' in path:
                    assert subprocess.check_output([output]) == b'cache-ok\n'
            assert fixture.read_bytes() == original
            checked+=1
    def duplicate_needed(image, view):
        tag,value,_=next(row for row in view.dynamic() if row[0]==1)
        dyn=view.named(b'.dynamic');off=dyn[4]+len(view.dynamic())*16
        struct.pack_into('<QQ',image,off,tag,value)
    def pathname_needed(image, view):
        for tag,value,off in view.dynamic():
            if tag==1: struct.pack_into('<Q',image,off+8,pathoff)
    def last_runpath(image, view):
        override=b'$ORIGIN/last\0'
        image[pool[4]+pathoff+600:pool[4]+pathoff+600+len(override)]=override
        dyn=view.named(b'.dynamic');off=dyn[4]+len(view.dynamic())*16
        struct.pack_into('<QQ',image,off,29,pathoff+600)
    for label,edit,expected in [
        ('duplicate-needed',duplicate_needed,desc(str(libs),(b'libc.so.6',b'libc.so.6'))),
        ('pathname-needed',pathname_needed,None),
        ('last-runpath',last_runpath,desc('$ORIGIN/last')),
    ]:
        fixture=source(str(libs),label+'.input',edit)
        before=fixture.read_bytes()
        for n,tool in enumerate(tools):
            output=root/f'{label}.{n}.output'
            run(tool,['--build-resolution-cache','--output',output,fixture])
            assert Elf(output.read_bytes()).descriptor()==expected,(label,tool)
            assert fixture.read_bytes()==before
            checked+=1
    # A readable candidate appearing later makes an existing descriptor stale.
    later=root/'later';later.mkdir()
    fixture=source(f'{libs}:{later}','stale.input')
    for n,tool in enumerate(tools):
        output=root/f'stale.{n}.output'
        run(tool,['--build-resolution-cache','--output',output,fixture])
        original=output.read_bytes();(later/'libc.so.6').write_text('appeared')
        result=run(tool,['--build-resolution-cache',output],False)
        assert b'already present' in result.stderr and output.read_bytes()==original
        (later/'libc.so.6').unlink()
        checked+=1
    # Only source-equivalent dependency/path edits invalidate the note.
    fixture=source('$ORIGIN', 'edit.input')
    edits=[(['--set-rpath','$ORIGIN'],True),(['--force-rpath','--set-rpath','$ORIGIN'],True),
           (['--set-rpath','relative'],False),(['--remove-rpath'],False),
           (['--remove-needed','absent.so'],True),(['--remove-needed','libc.so.6'],False),
           (['--replace-needed','absent.so','another.so'],True),
           (['--replace-needed','libc.so.6','another.so'],False),
           (['--add-needed','another.so'],False),(['--shrink-rpath'],True)]
    for n,tool in enumerate(tools):
        cached=root/f'edits.{n}.cached'
        run(tool,['--build-resolution-cache','--output',cached,fixture])
        original=cached.read_bytes();note=Elf(original).named(b'.note.nixos.ldcache')
        for index,(args,kept) in enumerate(edits):
            output=root/f'edit.{n}.{index}'
            run(tool,[*args,'--output',output,cached])
            data=output.read_bytes()
            assert (Elf(data).descriptor() is not None)==kept,(tool,args)
            if not kept:
                assert data[note[4]:note[4]+note[5]] == b'\0'*note[5],(tool,args,'old descriptor not scrubbed')
            assert cached.read_bytes()==original
            checked+=1
    # Put the cache before the section-name table, and elect an actual local
    # static SECTION symbol for that table. Removing the cache must transport
    # that symbol's section index, independently of dynamic-symbol lookups.
    cached=root/'section-owner.cached'
    run(lean,['--build-resolution-cache','--output',cached,fixture])
    image=bytearray(cached.read_bytes());view=Elf(image)
    note=view.named(b'.note.nixos.ldcache');noteidx=view.sh.index(note)
    namesidx=view.h[13];tableoff=view.h[6]
    left=bytes(image[tableoff+64*noteidx:tableoff+64*(noteidx+1)])
    right=bytes(image[tableoff+64*namesidx:tableoff+64*(namesidx+1)])
    image[tableoff+64*noteidx:tableoff+64*(noteidx+1)]=right
    image[tableoff+64*namesidx:tableoff+64*(namesidx+1)]=left
    struct.pack_into('<H',image,62,noteidx)
    view=Elf(image);symtab=view.named(b'.symtab');assert symtab and symtab[5]>=48
    pos=symtab[4]+24
    struct.pack_into('<IBBHQQ',image,pos,0,3,0,noteidx,0,0)
    shared=root/'section-owner.input';shared.write_bytes(image)
    for n,tool in enumerate(tools):
        output=root/f'section-owner.{n}.output'
        run(tool,['--remove-rpath','--output',output,shared])
        data=output.read_bytes();view=Elf(data);symtab=view.named(b'.symtab')
        index=struct.unpack_from('<H',data,symtab[4]+24+6)[0]
        assert index==view.h[13],(tool,'static section owner not transported',index,view.h[13])
        assert shared.read_bytes()==image
        checked+=1
    # File and virtual offsets for a cache note need not be tied across BSS.
    cc=os.environ.get('CC','cc')
    live=root/'live'; live.mkdir()
    subprocess.run([cc,'-shared','-fPIC','-DCACHE_PROBE_LIBRARY','fixtures/cache-bss.c',
                    '-o',live/'libcacheprobe.so','-ldl'],check=True)
    original=root/'large-bss'
    subprocess.run([cc,'fixtures/cache-bss.c','-o',original,'-L'+str(live),'-lcacheprobe','-ldl',
                    '-Wl,-z,max-page-size=65536,-z,relro,-rpath,'+str(live)],check=True)
    original_data=original.read_bytes()
    original_view=Elf(original_data)
    for page in [4096,65536]:
        target=root/f'compact-{page}'
        run(lean,['--page-size',str(page),'--build-resolution-cache','--output',target,original])
        data=target.read_bytes(); view=Elf(data)
        assert len(data)<2*1024*1024 and view.descriptor() is not None
        note=view.named(b'.note.nixos.ldcache')
        assert note[3]-note[4]>=16*1024*1024 and note[3]%65536==note[4]%65536
        assert view.named(b'.bss')[3:6]==original_view.named(b'.bss')[3:6]
        phoff=view.h[5]; length=view.h[10]*56
        assert phoff+length<=len(original_data) and not any(original_data[phoff:phoff+length])
        assert [p[3] for p in view.ph if p[0]==6]==[phoff]
        old_relro=[p for p in original_view.ph if p[0]==0x6474e552]
        assert old_relro and old_relro==[p for p in view.ph if p[0]==0x6474e552]
        subprocess.run([target],check=True)
        run(lean,['--build-resolution-cache',target]); assert target.read_bytes()==data
        run(lean,['--remove-rpath',target]); assert Elf(target.read_bytes()).descriptor() is None
        subprocess.run([target],env=dict(os.environ,LD_LIBRARY_PATH=str(live)),check=True)
        checked+=1
    # First move the pool to the RX tail, then build the compact cache. The
    # enlarged pool would overwrite the PHT while still fitting the RX LOAD.
    grown=root/'grown'
    path=':'.join([str(live)]*3)
    run(lean,['--set-rpath',path,'--output',grown,original])
    cached=root/'cached-grown'
    run(lean,['--build-resolution-cache','--output',cached,grown])
    cached_bytes=cached.read_bytes()
    view=Elf(cached_bytes); pool=view.named(b'.dynstr'); active=view.h[5]
    larger_end=pool[4]+pool[5]+len(path)+len(str(live))+2
    owner,load=next((i,p) for i,p in enumerate(view.ph) if p[0]==1 and
                    p[2]<=pool[4] and larger_end<=p[2]+p[5])
    assert pool[4]+pool[5]<=active<larger_end and load[5]==load[6]
    for extra in (0,1):
        # A single zero-fill byte at RX end rules out extending its file size.
        image=bytearray(cached_bytes)
        struct.pack_into('<Q',image,active+owner*56+40,load[6]+extra)
        source=root/f'cached-rx-{extra}'; source.write_bytes(image)
        output=root/f'grown-path-{extra}'
        run(lean,['--add-rpath',live,'--output',output,source])
        final=Elf(output.read_bytes())
        assert final.descriptor() is None
        assert run(lean,['--print-rpath',output]).stdout.rstrip(b'\n')==(path+':'+str(live)).encode()
        subprocess.run([output],check=True)
        assert source.read_bytes()==image
        checked+=1
    assert cached.read_bytes()==cached_bytes
    # A single unowned nonzero input byte prevents writing this candidate.
    marker=root/'occupied'; edited=bytearray(original_data); edited[phoff]=0x5a; marker.write_bytes(edited)
    target=root/'fallback'
    run(lean,['--build-resolution-cache','--output',target,marker])
    data=target.read_bytes(); assert data[phoff]==0x5a and len(data)>=16*1024*1024
    assert Elf(data).descriptor() is not None
    subprocess.run([target],check=True)
    assert original.read_bytes()==original_data and marker.read_bytes()==edited
    checked+=1
    print(f'PASS: {checked} cache CLI construction/idempotence/stale/edit controls'+(' against upstream' if cpp else ''))
PY
