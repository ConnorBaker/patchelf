"""Change one note header property on an otherwise identical published, named-only GNU package."""
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
compact = here.parents[2]
base = runpy.run_path(str(compact/'resolution-note/section-owners/absent/joined/refined/check.py'))
editor = Path(sys.argv[1]).resolve()

def sections(data):
    at, = struct.unpack_from('<Q',data,40)
    stride,count,names = struct.unpack_from('<3H',data,58)
    rows = [struct.unpack_from('<IIQQQQIIQQ',data,at+i*stride) for i in range(count)]
    strings = rows[names][4]
    return [(at+i*stride,data[strings+s[0]:data.index(0,strings+s[0])],s) for i,s in enumerate(rows)]

def ordinary(d, pkg):
    b = pkg.read_bytes()
    rows = sections(b)
    idx = next(i for i,(_,name,_) in enumerate(rows) if name == b'.strtab')
    dyn = next(pos for pos,name,_ in rows if name == b'.dynamic')
    altered = bytearray(b)
    struct.pack_into('<I',altered,dyn+40,idx)
    assert all(b[s[4]:s[4]+s[5]] == altered[s[4]:s[4]+s[5]] for _,_,s in rows if s[1] != 8)
    other = d/'second-source.so'
    other.write_bytes(altered)
    for src in [pkg,other]:
        proc = subprocess.run([sys.executable,'-c',
            'import ctypes,sys; sys.exit(ctypes.CDLL(sys.argv[1]).value())',src])
        assert proc.returncode == 17
        for flag,value in [('--set-rpath','/new/search'),('--set-soname','library-renamed-for-package.so')]:
            out = d/'destination'
            out.write_bytes(b'sentinel')
            r = subprocess.run([editor/'.lake/build/bin/patchelf',flag,value,'--output',out,src],capture_output=True)
            if src == pkg:
                assert r.returncode == 0
                q = '--print-rpath' if flag == '--set-rpath' else '--print-soname'
                assert subprocess.check_output([editor/'.lake/build/bin/patchelf',q,out]).strip() == value.encode()
            else:
                assert r.returncode != 0 and out.read_bytes() == b'sentinel'
            print('ordinary' if src == pkg else 'altered sh_link',flag,'guest',proc.returncode,
                  'status',r.returncode,r.stderr.decode().strip())

with tempfile.TemporaryDirectory(prefix='elected-read-') as tmp:
    d = Path(tmp)
    lib = d/'lib'
    lib.mkdir()
    name = base['LIB']
    base['link'](lib/name,'int value(void){return 17;}','-Wl,--build-id=none','-Wl,-soname,'+name,'-Wl,-rpath,/old/search')
    ordinary(d,lib/name)
    original = base['linked'](d,'aux',lib,True)
    published = d/'published'
    subprocess.run([editor/'.lake/build/bin/patchelf','--build-resolution-cache','--output',published,original],check=True)
    old, out = original.read_bytes(), published.read_bytes()
    old_sections = [(label,s[4],s[5]) for _,label,s in sections(old) if s[1] != 8 and s[5]]
    assert {b'.dynamic',b'.dynstr',b'.text',b'.shstrtab'} <= {n for n,_,_ in old_sections}
    header, = [(i,p) for i,p in base['rows'](out) if p[0] == 4]
    at,p = header
    s, = [s for label,s in base['named'](out) if label == b'.note.nixos.ldcache']
    assert (s[4],s[3],s[5]) == (p[2],p[3],p[5]) and p[7] == 4
    expected = name.encode()+b'\0='+bytes(lib/name)+b'\0\0'
    (d/'expected').write_bytes(expected)
    for key,pos,fmt,value,rt,direct in [
        ('ordinary',at+48,'Q',4,True,True),('aligned8',at+48,'Q',8,False,True),
        ('other-type',s[4]+8,'I',0,False,False),('other-owner',s[4]+12,'B',ord('Y'),False,True)]:
        b = bytearray(out)
        struct.pack_into('<'+fmt,b,pos,value)
        target = d/key
        target.write_bytes(b)
        target.chmod(0o755)
        assert all(old[i:i+n] == b[i:i+n] for _,i,n in old_sections)
        got = subprocess.check_output([target])
        assert got == (expected if direct else b'')
        row = subprocess.check_output(['lean','--run',here/'Read.lean',d/'expected',target],text=True,
                 env=dict(os.environ,LEAN_PATH=str(editor/'.lake/build/lib/lean'))).strip().split()
        assert row == [str(8 if key=='aligned8' else 4),str(len(expected)),'true','1' if rt else '0',str(rt).lower()]
        print(key,'old file sections',len(old_sections),'named bytes',len(expected),
              'mapped raw equals named',row[2],'runtime records',row[3],'guest descriptor',direct)
