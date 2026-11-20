"""Cross the named section query with a valid, independent PT_INTERP."""
import argparse,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('source','editor','out'):
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.out.mkdir();src=a.source.read_bytes()
sh=struct.unpack_from('<Q',src,40)[0]
sn,names=struct.unpack_from('<HH',src,60)
namesoff=struct.unpack_from('<Q',src,sh+64*names+24)[0]
si=next(q for q in range(sh,sh+64*sn,64) if src[namesoff+struct.unpack_from('<I',src,q)[0]:].startswith(b'.interp\0'))
def run(args):
    r=subprocess.run(args,capture_output=True);return [r.returncode,r.stdout.hex(),r.stderr.hex()]
rows={}
for tag,content in [('valid',b'abc\0'),('nonterminal',b'\xff\xfeXY'),('single',b'\xff'),('zero',b''),('embedded',b'abc\0tail\xff')]:
    img=bytearray(src);off=len(img);img+=content;struct.pack_into('<Q',img,si+24,off);struct.pack_into('<Q',img,si+32,len(content))
    f=a.out/(tag+'.elf');f.write_bytes(img);f.chmod(0o755)
    q=run([a.editor,'--print-interpreter',f]);native=run([f])
    rows[tag]=dict(query=q,native=native)
print(json.dumps(rows,indent=2))
