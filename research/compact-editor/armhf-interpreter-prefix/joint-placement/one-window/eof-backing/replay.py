"""Run with EDITOR QEMU_I386 I386_LD I386_LIBC from the parent packet."""
from pathlib import Path
import hashlib
import json
import resource
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

s=runpy.run_path(str(Path(__file__).resolve().parents[1]/'subscriptions.py'))
E,P,I=s['E'],s['P'],s['I']
sha=lambda b: hashlib.sha256(b).hexdigest()

def guest_source(b,four=False):
    if not four:
        return s["enroll"](s["all_three"](b))
    code=bytearray();jumps=[]
    for op,va,k in [(b'\x66\x83',0x804802c,8),(b'\x80',0x8048020,b[32]),(b'\x80',0x804965c,0)]+([(b'\x80',0x804865c,32)] if four else []):
        code.extend(op+b'\x3d'+struct.pack('<I',va)+bytes([k])+b'\x75\x00');jumps.append(len(code)-1)
    complete=b'\xb8\x01\x00\x00\x00\xcd\x80'
    ok=b'\xbb\x00\x00\x00\x00'+complete
    for j in jumps:code[j]=len(code)+len(ok)-j-1
    b=s['enroll'](s['replace_entry'](b,code+ok+b'\xbb\x01\x00\x00\x00'+complete))
    if four:
        b=bytearray(b);st=E(b).section(b'.symtab')[1][4]+16*46
        assert b[st+12]==1 and int.from_bytes(b[st+8:st+12],'little')==0
        struct.pack_into('<II',b,st+4,0x804865c,1);struct.pack_into('<H',b,st+14,0xfff1);b=bytes(b)
    return b
def construct(src,move):
    e=E(src);(poolpos,poollen),_=e.strings();pool=src[poolpos:poolpos+poollen]+P+b'\0';ip=I+b'\0'
    rw,ph=next((i,p) for i,p in e.programs if p[0]==1 and p[6]&2)
    cd,comment=e.section(b'.comment');c=src[comment[4]:comment[4]+comment[5]]
    start=len(src);base=ph[2]-ph[1]; v=start+base; end=start+len(ip+pool)
    o=bytearray(src+ip+pool+(c if move else b''))
    for field in (16,20):struct.pack_into('<I',o,rw+field,end-ph[1])
    i,_=e.program(3);struct.pack_into('<5I',o,i+4,start,v,v,len(ip),len(ip))
    i,old=e.section(b'.interp'); struct.pack_into('<3I',o,i+12,v,start,len(ip));o[old[4]:old[4]+old[5]]=bytes(old[5])
    i,_=e.section(b'.dynstr');struct.pack_into('<3I',o,i+12,v+len(ip),start+len(ip),len(pool))
    _,dyn=e.section(b'.dynamic');rows=[(29,poollen)]
    for typ,n in struct.iter_unpack('<II',src[dyn[4]:dyn[4]+dyn[5]]):
        rows.append((typ,{5:v+len(ip),10:len(pool)}.get(typ,n)))
        if typ==0:break
    enc=b''.join(struct.pack('<II',*x) for x in rows);o[dyn[4]:dyn[4]+len(enc)]=enc
    if move:
        o[comment[4]:comment[4]+5]=bytes(5)
        struct.pack_into('<I',o,cd+16,end)
    return bytes(o)
def perm(b,protect):
    # Scan active dynamic table. DT_STRTAB supplies the runtime pool pointer.
    _,p=E(b).section(b'.dynamic')
    code=b'\xbe'+struct.pack('<I',p[3])+bytes.fromhex('833e05740583c608ebf68b7e04')
    if protect: code+=bytes.fromhex('89fb81e300f0ffffb900100000ba01000000b87d000000cd80')
    code+=bytes.fromhex('8a178817bb4d000000b801000000cd80')
    return s['replace_entry'](b,code)

def check(editor,qemu,loader,libc,work):
    assert sha(editor.read_bytes())==s['api']['NATIVE']
    root=work/'guest'
    (root/'lib').mkdir(parents=True);(root/'foo').mkdir()
    for n in ('ld-linux.so.2',I.decode().split('/')[-1]):
        shutil.copy(loader,root/'lib'/n)
    shutil.copy(libc,root/'foo/libc.so.6')
    baseline=(s['here'].parents[4]/'tests/no-rpath-prebuild/no-rpath-i386').read_bytes()
    queries=['--print-interpreter','--print-rpath','--print-needed']
    args=['--page-size','4096','--set-interpreter',I,'--set-rpath',P]
    def run(argv):
        return subprocess.run(argv,capture_output=True,cwd=work,env={'LC_ALL':'C'})
    old=I.replace(b'ld-linux-aarch64.so.1',b'ld-linux.so.2')+b'\n\nlibc.so.6\n'
    new=I+b'\n'+P+b'\nlibc.so.6\n'
    result={}
    for label,b in {'stock':baseline,'three':guest_source(baseline),'four':guest_source(baseline,True),
                    'past-neighbor':s['byte_reader'](baseline,0x804965d),'write':perm(baseline,False),'mprotect':perm(baseline,True)}.items():
        inp,issued=work/'input',work/'issued'
        inp.write_bytes(b);inp.chmod(0o755);issued.write_bytes(b'sentinel')
        main=run([editor,*queries,*args,'--output',issued,inp])
        if label in ('three','four'):
            assert main.returncode==1 and main.stdout==old.splitlines(keepends=True)[0]
            assert main.stderr==b'patchelf: no private LOAD-backed interpreter range\n'
            assert issued.read_bytes()==b'sentinel'
        else:
            assert main.returncode==0 and main.stdout==old and not main.stderr
        outcomes={'ordinary':dict(status=main.returncode,stdout=main.stdout.decode(),
                                  stderr=main.stderr.decode(),destination=sha(issued.read_bytes()))}
        for variant,c in {'original':b,'extend':construct(b,False),'move-comment':construct(b,True)}.items():
            f=work/'subject';f.write_bytes(c);f.chmod(0o755)
            current=E(c);original=E(b)
            p=run([editor,*queries,f])
            assert p.returncode==0 and not p.stderr and p.stdout==(old if variant=='original' else new)
            if variant!='original':
                assert current.interp()==I and current.strings()[1]==[(29,P.decode()),(1,'libc.so.6')]
            assert c[28:36]==b[28:36] and c[44:52]==b[44:52]  # PHT + SHT positions/counts
            for (i,a),(j,t) in zip(original.sections,current.sections,strict=True):
                assert i==j
                if a[1]==8 or i in [original.section(n)[0] for n in (b'.interp',b'.dynstr',b'.dynamic')]:
                    continue
                assert b[a[4]:a[4]+a[5]]==c[t[4]:t[4]+t[5]]
                if variant!='move-comment' or i!=original.section(b'.comment')[0]: assert a==t
            # The original needs an explicit path to the only libc. Edited files
            # must resolve that same library using the newly requested RUNPATH.
            cmd=[qemu,'-L',root,*(['-E','LD_LIBRARY_PATH=/foo'] if variant=='original' else []),f]
            g=run(cmd)
            wanted=({'original':{'write':-11,'mprotect':-11},'extend':{'three':1,'four':1,'past-neighbor':40,'write':77,'mprotect':-11},
                     'move-comment':{'four':1,'past-neighbor':40,'write':77,'mprotect':-11}}[variant]).get(label,0)
            assert g.returncode==wanted and g.stdout==(b'Hello world\n' if label=='stock' else b''), (cmd,g)
            assert (b'Segmentation fault' in g.stderr) if wanted==-11 else not g.stderr
            if label=='three' and variant=='move-comment':
                provider=root/'foo/libc.so.6'; withdrawn=provider.with_suffix('.away')
                provider.rename(withdrawn)
                try:
                    absent=run(cmd)
                    assert absent.returncode==127 and b'libc.so.6' in absent.stderr, absent
                finally:
                    withdrawn.rename(provider)
                outcomes['withdrawal_exit']=absent.returncode
            outcomes[variant]=dict(size=len(c),sha256=sha(c),guest_exit=g.returncode,guest_stdout=g.stdout.decode())
        result[label]=outcomes
    return result


if __name__=='__main__':
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with tempfile.TemporaryDirectory(prefix='i386-fixed-backing-') as d:
        print(json.dumps(check(*(Path(p).resolve() for p in sys.argv[1:]),Path(d)),indent=2))
