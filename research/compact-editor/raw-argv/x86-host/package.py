"""Run the x86-64 editor and two distinguishable x86-64 packages under qemu-user."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def main(editor, qemu, root, clang, lld):
    env = {'LC_ALL':'C', 'PATH':os.defpath}
    glibc = root/'lib'

    with tempfile.TemporaryDirectory(prefix='patchelf-x86-consumer-') as tmp:
        work = Path(tmp)
        base = work/'package'
        base.mkdir()
        raw, text = os.fsdecode(b'dir\xff'), 'dir\ufffd'
        lib_raw = os.fsdecode(b'libxpick-\xff.so')
        fixture = {}
        observed = {}

        def invoke(args, cwd=base, **kwargs):
            return subprocess.run(args, cwd=cwd, env=env, capture_output=True, **kwargs)

        def guest(label, file, *args, code=0):
            p = invoke([qemu,'-L',root,file,*args], cwd=work)
            assert p.returncode == code, (args,p)
            observed[label] = dict(status=p.returncode,stdout_hex=p.stdout.hex(),stderr_hex=p.stderr.hex())
            return p.stdout

        def compile(source):
            invoke([clang,'--target=x86_64-linux-gnu','-ffreestanding','-fPIC','-O2','-x','c','-','-c','-o',work/'next.o'],
                   input=source.encode(), check=True)

        def attest(label,path):
            b=path.read_bytes()
            assert b[:6]==b'\x7fELF\x02\x01' and struct.unpack_from('<H',b,18)[0]==62
            fixture[label]=hashlib.sha256(b).hexdigest()

        for sub,value in [('old',17),(raw,37),(text,53)]:
            (base/sub).mkdir()
            for lib in [lib_raw,'libxtwin.so']:
                compile(f'int pick(void) {{ return {value}; }}')
                path=base/sub/lib
                invoke([lld,'-m','elf_x86_64','-shared','-soname',lib,'--hash-style=gnu',work/'next.o','-o',path],check=True)
                attest(os.fsencode(sub+'/'+lib).hex(),path)

        source = base/os.fsdecode(b'input-\xff')
        twin = base/'input-\ufffd'
        for path,lib in [(source,lib_raw),(twin,'libxtwin.so')]:
            compile('extern int pick(void); int main(void) { return pick(); }')
            invoke([lld,'-m','elf_x86_64','-pie','-dynamic-linker','/lib64/ld-linux-x86-64.so.2','--hash-style=gnu',
                    '-z','now','-rpath','$ORIGIN/old',glibc/'Scrt1.o',glibc/'crti.o',work/'next.o',
                    base/'old'/lib,glibc/'libc.so.6',glibc/'crtn.o','-o',path], check=True)
            attest(os.fsencode(path.name).hex(),path)
        attest('editor',editor)
        guest('original_program',source,code=17)
        old_needed=b'libxpick-\xff.so\nlibc.so.6\n'
        assert guest('named_raw_input',editor,'--print-needed',source)==old_needed
        assert guest('named_text_input',editor,'--print-needed',twin)==b'libxtwin.so\nlibc.so.6\n'
        results=[]
        for label,sub,byfile in [('raw',raw,False),('text',text,False),('response',raw,True)]:
            dst=base/os.fsdecode(label.encode()+b'-out-\xff')
            path=b'$ORIGIN/'+os.fsencode(sub)
            operand=path
            if byfile:
                payload=base/os.fsdecode(b'operand-\xff')
                payload.write_bytes(path)
                (base/'operand-\ufffd').write_bytes(b'$ORIGIN/'+os.fsencode(text))
                operand=b'@'+os.fsencode(payload)
            assert guest(label+'_edit',editor,'--print-needed','--set-rpath',operand,'--output',dst,source)==old_needed
            assert guest(label+'_fresh',editor,'--print-rpath',dst)==path+b'\n'
            assert guest(label+'_needed',editor,'--print-needed',dst)==old_needed
            assert not dst.with_name(dst.name.replace(os.fsdecode(b'\xff'),'\ufffd')).exists()
            attest(label,dst)
            results.append((label,dst.name,53 if sub==text else 37))
        moved=base.rename(work/'relocated')
        for label,name,value in results:
            guest(label+'_moved',moved/name,code=value)
        (moved/raw/lib_raw).unlink()
        for label,name,value in results:
            guest(label+'_withdrawn',moved/name,code=127 if value==37 else 53)
        return dict(fixtures_sha256=fixture,observations=observed)


if __name__=='__main__':
    print(json.dumps(main(*(Path(arg).resolve() for arg in sys.argv[1:])),indent=2))
