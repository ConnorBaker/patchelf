"""Run the APT consumer after zeroing the declared PT_DYNAMIC file size while retaining its LOAD."""
import argparse,hashlib,json,os,re,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('fixtures','prior','current','old','cpp','out'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir();z={}
for base in ['rows-opposite','rows-section-only','rows-runtime-only','sht-nobits','r-only']:
    src=(a.fixtures/(base+'.elf')).read_bytes();start=64+4*56
    for label,filesz,memsz in [('full',592,592),('zero-file',0,592),('zero-both',0,0)]:
        n=base+'-'+label;b=bytearray(src);assert struct.unpack_from('<QQ',b,start+32)==(592,592)
        struct.pack_into('<QQ',b,start+32,filesz,memsz)
        out=a.out/n;out.write_bytes(b);out.chmod(0o755)
        def run(cmd,**kw):
            v=subprocess.run(cmd,capture_output=True,timeout=20,**kw);return v.returncode,v.stdout,v.stderr
        row={'sha':hashlib.sha256(b).hexdigest()}
        for tool in ['old','prior','current','cpp']:
            rc,text,err=run([getattr(a,tool),'--print-rpath',out]);row[tool]=[rc,text.hex(),err.decode(errors='backslashreplace').strip()]
        rc,text,err=run([out,'--version'],cwd=a.fixtures,env={'PATH':os.defpath,'LC_ALL':'C','LD_DEBUG':'libs'})
        row['native']=[rc,text.decode(errors='backslashreplace').strip(),[x.hex() for x in re.findall(br'calling init: (.*libapt-private.so.0.0)\s*$',err,re.M)]]
        z[n]=row
(a.out/'results.json').write_text(json.dumps(z,indent=2)+'\n')
for k,v in z.items():print(k,v['current'],v['native'][:2])
