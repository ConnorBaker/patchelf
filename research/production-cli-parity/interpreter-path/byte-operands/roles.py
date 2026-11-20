"""Exercise ELF section queries independently from kernel-selected program paths."""
import argparse, hashlib, json, os, shutil, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for arg in ('source','editor','loader','out'):
    p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
d=os.fsencode(a.out.resolve())
def run(args):
    try:
        result=subprocess.run(args,cwd=d,capture_output=True)
        return [result.returncode,result.stdout.hex(),result.stderr.hex()]
    except OSError as e:
        return [None,e.errno]
orig=a.source.read_bytes()
ph=struct.unpack_from('<Q',orig,32)[0];n=struct.unpack_from('<H',orig,56)[0]
pi=next(i for i in range(ph,ph+n*56,56) if struct.unpack_from('<I',orig,i)[0]==3)
offset=struct.unpack_from('<Q',orig,pi+8)[0];size=struct.unpack_from('<Q',orig,pi+32)[0]
assert orig[offset+size-1]==0
payload=orig[offset:offset+size]
same=b'./'+b'a'*(size-4)+b'\xff'
assert len(same)==size-1
for name in [b'ld-a',b'ld-b',same[2:]]:
    shutil.copy2(a.loader,d+b'/'+name)
def setq(img,off,val):struct.pack_into('<Q',img,off,val)
def seti(img,off,val):struct.pack_into('<I',img,off,val)
rows={}
for tag,target in [('width',same),('split-existing',payload[:-1]),('split-new',b'./ld-b'),('terminal',same),('no-program',same),('first',same)]:
    img=bytearray(orig)
    if tag in ('split-existing','split-new','first'):
        old=len(img);alt=b'./ld-a\0';img+=alt
        setq(img,pi+8,old);setq(img,pi+32,len(alt));setq(img,pi+40,len(alt))
        if tag=='first':
            note=next(i for i in range(pi+56,ph+n*56,56) if struct.unpack_from('<I',orig,i)[0]==4)
            img[note:note+56]=orig[pi:pi+56]
    if tag=='terminal':img[offset+size-1]=ord('x')
    if tag=='no-program':seti(img,pi,0)
    src=d+b'/src-'+tag.encode();dst=d+b'/dst-'+tag.encode()
    Path(os.fsdecode(src)).write_bytes(img);os.chmod(src,0o755)
    editor=os.fsencode(a.editor.resolve())
    # no-program may segfault if entered without relocations. Only launch actual interpreters.
    origloaded=run([src]) if tag!='no-program' else None
    before=run([editor,b'--print-interpreter',src])
    Path(os.fsdecode(dst)).write_bytes(b'sentinel')
    result=run([editor,b'--set-interpreter',target,b'--output',dst,src])
    after=Path(os.fsdecode(dst)).read_bytes()
    row=dict(before=before,original_process=origloaded,edit=result,untouched=after==b'sentinel')
    if result[0]==0:
        os.chmod(dst,0o755)
        row.update(printed=run([editor,b'--print-interpreter',dst]),loaded=run([dst]))
    rows[tag]=row
print(json.dumps(rows,indent=2))
