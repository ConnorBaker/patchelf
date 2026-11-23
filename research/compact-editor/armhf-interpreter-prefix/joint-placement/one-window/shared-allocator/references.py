import argparse
import hashlib
import json
import os
import resource
import runpy
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

def run(a,**kw):
    return subprocess.run(a,capture_output=True,**kw)
def digest(x):return hashlib.sha256(x).hexdigest()

def marked(s,stock,old,lo,n):
    b=bytearray(stock);e=s['E'](b)
    ip,p=e.program(3);it,i=e.section(b'.interp');nt,_=e.program(4)
    raw=old+b'\0'; assert i[4]+len(raw)+1<=e.section(b'.hash')[1][4]
    for at,row in e.sections:
        if row[1]==7:struct.pack_into('<I',b,at+20,0)
    struct.pack_into('<II',b,nt+16,0,0)
    struct.pack_into('<II',b,ip+16,len(raw),len(raw));struct.pack_into('<I',b,it+20,len(raw))
    b[i[4]:i[4]+len(raw)+1]=raw+b'G'
    if not n: return bytes(b)
    st=e.section(b'.symtab')[1][4]+46*16; assert b[st+12]==1
    struct.pack_into('<II',b,st+4,p[2]+lo,n);struct.pack_into('<H',b,st+14,0xfff1)
    # Read all n enrolled bytes at the original VA. Only the numeric digest is embedded.
    expected=0
    for x in raw[lo:lo+n]:expected=(33*expected+x)&0xffffffff
    code=(b'\xbe'+struct.pack('<I',p[2]+lo)+b'\xb9'+struct.pack('<I',n)+bytes.fromhex('31c06bc0210fb61601d046e2f5')+
          b'\x3d'+struct.pack('<I',expected)+bytes.fromhex('0f95c30fb6dbb801000000cd80'))
    return s['replace_entry'](bytes(b),code)

def check(work,stock,s,tools,qemu,loader,libc):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    guest=work/'guest';(guest/'foo').mkdir(parents=True);shutil.copy2(libc,guest/'foo/libc.so.6')
    nix=work/'nix';nix.mkdir(exist_ok=True)
    u=f'local?store={nix}/store&state={nix}/state&log={nix}/log'
    build=['nix-build','--eval-store',u,'--store',u,'--no-sandbox','--no-out-link','--option','substituters','']
    dep=work/'dep.nix';dep.write_text('derivation { name="interp"; system=builtins.currentSystem; builder="/bin/sh"; args=["-c" "echo donor > \\"$out\\""]; }')
    depname=Path(subprocess.check_output([*build,dep],stderr=subprocess.DEVNULL).decode().strip()).name
    hashpart=depname.split('-')[0].encode()
    old=b'/nix/store/'+depname.encode()+b'/lib/ld.so.2'
    short=b'/lib/ld-linux.so.2';long=b'/lib/'+b'z'*77+b'/ld.so.2'
    for name in (old,short,long):
        ld=guest/name[1:].decode();ld.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(loader,ld)
    drv=work/'scan.nix'
    drv.write_text('derivation { name="emitted"; system=builtins.currentSystem; donor=import ./dep.nix; artifact=builtins.path { path=builtins.toPath (builtins.getEnv "ARTIFACT"); name="elf"; }; builder="/bin/sh"; args=["-c" "/bin/cp \\"$artifact\\" \\"$out\\""]; }')
    def registered(f):
        storepath=subprocess.check_output([*build,drv],env={**os.environ,'ARTIFACT':str(f.resolve())},stderr=subprocess.DEVNULL).decode().strip()
        refs=subprocess.check_output(['nix-store','--store',u,'--query','--references',storepath]).decode().splitlines()
        return any(Path(r).name==depname for r in refs)
    src,out=work/'source',work/'issued'
    P=s['P'];cases={};sources={}
    for label,lo,n in [('free',0,0),('slash',0,1),('inside-hash',14,1),('last-component',len(old)-7,8),('full',0,len(old)+1)]:
        b=marked(s,stock,old,lo,n);src.write_bytes(b);src.chmod(0o755)
        def exe(path,needs_provider):
            return run([qemu,'-L',guest,*(['-E','LD_LIBRARY_PATH=/foo'] if needs_provider else []),path],env={'LC_ALL':'C'}).returncode
        assert exe(src,True)==0 and registered(src)
        sources[label]=digest(b)
        for t,tool in tools.items():
            for cmd,name,rest in [('long',long,[]),('compound',long,['--set-rpath',P]),('short',short,[])]:
                key=f'{label}/{t}/{cmd}';out.write_bytes(b'sentinel');out.chmod(0o755)
                r=run([tool,'--page-size','4096','--set-interpreter',name,*rest,'--output',out,src])
                row={'status':r.returncode,'diagnostic':r.stderr.decode().strip()}
                if r.returncode:
                    assert out.read_bytes()==b'sentinel'
                else:
                    c=out.read_bytes(); e=s['E'](c)
                    row.update(size=len(c),sha256=digest(c),hash_hits=c.count(hashpart),raw_hits=c.count(old),new_hits=c.count(name),
                               nix_reference=registered(out),guest=exe(out,not rest),named=e.interp().decode(),offset=e.program(3)[1][1])
                    assert row['nix_reference']==(hashpart in c) and e.interp()==name
                    if rest: assert e.strings()[1][0]==(29,P.decode())
                cases[key]=row
                print(key,row.get('nix_reference','refused'),row.get('guest'),row.get('offset'),flush=True)
    return {"donor":depname,"nix":subprocess.check_output(["nix-store","--version"]).decode().strip(),
            "editors":{t:digest(f.read_bytes()) for t,f in tools.items()},"sources":sources,"cases":cases}

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    s=runpy.run_path(str(here.parent/'subscriptions.py'))
    parser=argparse.ArgumentParser(description="Register each real emitted ELF as a Nix derivation output in a private store.")
    for arg in ("qemu","loader","libc","receipt"):
        parser.add_argument(arg,type=Path)
    parser.add_argument("editors",type=Path,nargs="+")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result=check(Path(directory),(s["here"].parents[4]/"tests/no-rpath-prebuild/no-rpath-i386").read_bytes(),s,
                     {t.name:t.resolve() for t in args.editors},args.qemu,args.loader,args.libc)
    args.receipt.write_text(json.dumps(result,indent=2)+"\n")
