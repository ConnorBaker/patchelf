"""Verify the bounded RX prefix using an actual i386 loader and a live auxv reader."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
mod = runpy.run_path(str(HERE/'prefix.py'))
build, Elf, I, P, subs = (mod[k] for k in ('prefix','Elf','interpreter','runpath','source'))
existing = runpy.run_path(str(HERE.parent/'eof-backing/replay.py'))


def check(c, w):
    def run(cmd, **kw):
        return subprocess.run(cmd, capture_output=True, cwd=w, timeout=15,
                              env={'LC_ALL':'C', 'PATH':os.defpath}, **kw)
    assert sha256(c.editor.read_bytes()).hexdigest() == subs['api']['NATIVE']
    raw = (subs['here'].parents[4]/'tests/no-rpath-prebuild/no-rpath-i386').read_bytes()
    assert sha256(raw).hexdigest() == 'abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
    (w/'root/lib').mkdir(parents=True)
    (w/'root/foo').mkdir()
    for name in ('ld-linux.so.2',I.decode().split('/')[-1]):
        shutil.copy2(c.loader,w/'root/lib'/name)
    shutil.copy2(c.libc,w/'root/foo/libc.so.6')
    run([c.clang, '-target', 'i386-linux-gnu', '-c', HERE/'auxv.S', '-o', 'auxv.o'],check=True)
    run([c.objcopy, '-I','elf32-little','-O','binary','-j','.text','auxv.o','auxv.bin'],check=True)
    trace = subs['enroll'](subs['replace_entry'](raw,(w/'auxv.bin').read_bytes()))
    cases = {'stock':raw,'three':existing['guest_source'](raw),
             'four':existing['guest_source'](raw,True),
             'pool-write':subs['enroll'](existing['perm'](raw,False)),'auxv':trace,
             'new-address':subs['enroll'](subs['byte_reader'](raw,0x8047034))}
    result = {}
    for subject, original in cases.items():
        result[subject] = {}
        old = Elf(original)
        for label, data in [('original',original),('one',build(original)),
                            ('old-header',build(original,False,False)),('fixed-shoff',build(original,True))]:
            dst, again = w/'rendered', w/'again'
            dst.write_bytes(data)
            dst.chmod(0o755)
            image = Elf(data)
            phoff,shoff = struct.unpack_from('<II', data, 28)
            assert len(image.programs) == 8 and len(image.sections) == 38
            q = [c.qemu,'-L',w/'root']
            g = run([*q, *(['-E','LD_LIBRARY_PATH=/foo'] if label=='original' else []),dst])
            info = {'bytes':len(data),'guest_exit':g.returncode,'sha256':sha256(data).hexdigest()}
            if subject=='new-address':
                if label=='original': assert g.returncode == -11
                elif label in ('one','old-header'): assert g.returncode == ord('/')
            else:
                assert g.returncode == (-11 if subject=='pool-write' else 0),(subject,label,g)
            if subject=='auxv':
                ptr,width,count = struct.unpack_from('<III',g.stdout)
                live = g.stdout[12:12+width*count]
                assert (ptr,width,count)==(0x8048034,32,8) and live==data[phoff:phoff+256]
                assert image.program(6)[1][1:3] == (phoff,ptr)
                linked = g.stdout[268:320]
                assert linked == (original[:52] if label=='old-header' else data[:52])
                addr, = struct.unpack_from('<I',g.stdout,320)
                read, = struct.unpack_from('<i',g.stdout,len(g.stdout)-4)
                assert addr == 0x8048000+struct.unpack_from('<I',linked,28)[0]
                assert read==(-14 if label=='fixed-shoff' else 256)
                if read==256: assert g.stdout[324:-4] == live
                info.update(file_phoff=phoff,file_shoff=shoff,auxv=ptr,linked_header_pht=addr,linked_read=read)
            elif subject != 'new-address':
                assert g.stdout == (b'Hello world\n' if subject=='stock' else b'')
            if label!='original':
                assert image.interp()==I and image.strings()[1]==[(29,P.decode()),(1,'libc.so.6')]
                cmd=[c.editor,'--print-interpreter','--print-rpath','--print-needed',dst]
                assert run(cmd,check=True).stdout == I+b'\n'+P+b'\nlibc.so.6\n'
                for (i,a),(j,b) in zip(old.sections,image.sections,strict=True):
                    if a[1]!=8 and i not in [old.section(n)[0] for n in (b'.interp',b'.dynamic',b'.dynstr')]:
                        assert original[a[4]:a[4]+a[5]] == data[b[4]:b[4]+b[5]]
                if subject in ('three','four'):
                    run([c.editor,'--page-size','4096','--set-interpreter',I,'--set-rpath',P,'--output',again,dst],check=True)
                    assert again.read_bytes()==data
                    run([c.editor,'--set-rpath','/foo','--output',again,dst],check=True)
                    assert run([*q,again],check=True).stdout==b''
            if subject=='stock' and label=='one':
                def different(entries, revised):
                    return [sum(u!=v for u,v in zip(a,b,strict=True)) for (_,a),(_,b) in zip(entries,revised,strict=True)]
                programs = different(old.programs,image.programs)
                sections = different(old.sections,image.sections)
                aligned = sum(a!=b for a,b in zip(original,data[4096:],strict=True))
                assert (sum(programs),sum(i>0 for i in programs),sum(sections),sum(i>0 for i in sections),aligned)==(14,7,41,37,186)
                info.update(changed_program_fields=programs,changed_section_fields=sections,changed_aligned_bytes=aligned)
            if subject=='stock':
                decoded = run([c.readelf,'--debug-dump=decodedline',dst],check=True).stdout
                if label=='original': origDebug=decoded
                else: assert decoded==origDebug
            result[subject][label] = info
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for k in ('editor','qemu','loader','libc','clang','objcopy','readelf'):
        parser.add_argument(k,type=lambda s:Path(s).resolve())
    config=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix='compact-rx-prefix-') as w:
        print(json.dumps(check(config,Path(w)),indent=2))
