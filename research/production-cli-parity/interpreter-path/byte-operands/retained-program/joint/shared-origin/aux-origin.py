"""Substitute an observer interpreter and inspect AT_PHDR before glibc startup."""
import argparse,json,os,shutil,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('qemu','sysroot','probe','before','after','out'):
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();out=a.out.resolve();out.mkdir();records={}
for label,src in [('before',a.before),('after',a.after)]:
    root=out/label;root.mkdir()
    for mode in ('different','equal','extend-different'):
        original=src/(mode+'.out');b=original.read_bytes()
        base=struct.unpack_from('<Q',b,32)[0];n=struct.unpack_from('<H',b,56)[0]
        rows=[struct.unpack_from('<IIQQQQQQ',b,base+56*i) for i in range(n)]
        ip=next(r for r in rows if r[0]==3);name=b[ip[2]:ip[2]+ip[5]].split(b'\0')[0];assert name.startswith(b'./')
        shutil.copy2(a.probe,os.fsencode(root)+b'/'+name[2:])
        r=subprocess.run([a.qemu,'-L',a.sysroot,original],cwd=root,capture_output=True)
        address=int.from_bytes(r.stdout[:8],'little')
        got=r.stdout[8:];expected=b[base:base+120]
        records[label+'-'+mode]=dict(rc=r.returncode,programOffset=base,explicit=next(x[3] for x in rows if x[0]==6),
            rows=n,auxv=hex(address),readLen=len(got),matches=got==expected,returned=got.hex(),wanted=expected.hex())
print(json.dumps(records,indent=2))
