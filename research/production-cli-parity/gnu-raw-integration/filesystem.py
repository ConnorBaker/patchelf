"""Replay filesystem responses seen by the real shrink operation; bound FIFO/writer time."""
import hashlib, json, os, struct, subprocess, sys
from pathlib import Path

def sha(value): return hashlib.sha256(value).hexdigest()
def refs(buf):
    shoff,=struct.unpack_from('<Q',buf,40)
    stride,count,ni=struct.unpack_from('<3H',buf,58)
    ss=[struct.unpack_from('<IIQQQQIIQQ',buf,shoff+i*stride) for i in range(count)]
    nm=buf[ss[ni][4]:ss[ni][4]+ss[ni][5]]
    sections={bytes(nm[s[0]:nm.index(0,s[0])]):s for s in ss}
    dyn,pool=sections[b'.dynamic'],sections[b'.dynstr']
    pairs={}
    for o in range(dyn[4],dyn[4]+dyn[5],16):
        tag,value=struct.unpack_from('<QQ',buf,o)
        if tag==0:break
        if tag in (1,15,29):
            start=pool[4]+value
            pairs[tag]=start,bytes(buf[start:buf.index(0,start)])
    return pairs
def setup(root):
    root.mkdir()
    src=root/'base.so'
    subprocess.run(['cc','-x','c','-','-shared','-fPIC','-Wl,--no-as-needed','-lc','-Wl,-rpath,'+'Z'*700,'-o',src],input=b'int example(void){return 5;}',check=True)
    base=src.read_bytes()
    for label in ('valid-raw-dir','valid-raw-needed','enoent','enotdir','eacces','directory','51bytes','missing-then-short','non-elf','wrong-machine','fifo-raw','fifo-text','fifo-after-satisfied'):
        folder=root/label;folder.mkdir(); path=bytearray(base)
        encoded=os.fsencode(folder)+b'/'+(b'lib' if label in ('valid-raw-needed','fifo-text') else b'lib-\xff')
        basename=b'lib\xfe.so.6' if label=='valid-raw-needed' else b'libc.so.6'
        need,pool=refs(path)[1];assert len(basename)==len(pool);path[need:need+len(basename)]=basename
        if label=='enotdir':open(encoded,'wb').close()
        else:os.mkdir(encoded)
        filename=encoded+b'/'+basename
        if label=='directory': os.mkdir(filename)
        elif label in ('fifo-raw','fifo-text'):os.mkfifo(filename)
        elif label not in ('enoent','enotdir'):
            hdr=bytearray(base[:52])
            if label in ('51bytes','missing-then-short'):hdr=hdr[:-1]
            if label=='non-elf':hdr[0]=0
            if label=='wrong-machine':hdr[18:20]=b'\xff\xff'
            with open(filename,'wb') as f:f.write(hdr)
            if label=='eacces':os.chmod(filename,0)
        rpath=encoded+b':'+os.fsencode(folder)+b'/missing'
        if label=='missing-then-short':
            rpath=os.fsencode(folder)+b'/missing:'+encoded
        if label=='fifo-after-satisfied':
            later=os.fsencode(folder)+b'/later';os.mkdir(later);os.mkfifo(later+b'/'+basename)
            rpath+=b':'+later
        start,old=refs(path)[29]
        assert len(rpath)<=len(old)
        path[start:start+len(rpath)+1]=rpath+b'\0'
        (folder/'source.so').write_bytes(path)
    return root
def run(root,writer,output):
    output.mkdir()
    records=[]
    for folder in sorted(root.iterdir()):
        if not folder.is_dir():continue
        src=folder/'source.so';before=src.read_bytes(); label=folder.name; out=output/(label+'.so')
        rpath=refs(before)[29][1]
        filename=rpath.split(b':')[0]+b'/'+refs(before)[1][1]
        feeding=None
        if label in ('fifo-raw','fifo-text'):
            feeding=subprocess.Popen([sys.executable,'-c','import os,sys; f=os.open(os.fsencode(sys.argv[1]),os.O_WRONLY); os.write(f,open(sys.argv[2],"rb").read(52)); os.close(f)',filename,root/'base.so'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        try:
            cmd=subprocess.run([writer,'--shrink-rpath','--output',out,src],capture_output=True,timeout=5)
        finally:
            if feeding:
                try:feeding.wait(2)
                except subprocess.TimeoutExpired:feeding.kill();feeding.wait()
        rp=None
        if out.is_file(): rp=(refs(out.read_bytes()).get(29) or refs(out.read_bytes()).get(15) or (None,b''))[1]
        assert before==src.read_bytes()
        records.append(dict(case=label,input=sha(before),exit=cmd.returncode,diagnostic=cmd.stderr.decode('utf-8','backslashreplace'),effective=rpath.split(b':')[0].hex() if rp==rpath.split(b':')[0] else None if rp is None else rp.hex(),kept_active=rp==rpath.split(b':')[0],output=out.is_file()))
    (output/'results.json').write_text(json.dumps(dict(writer=sha(writer.read_bytes()),rows=records),indent=2)+'\n')
if __name__=='__main__':
    op=sys.argv[1];root=Path(sys.argv[2]).resolve()
    if op=='setup':setup(root)
    else:run(root,Path(sys.argv[3]).resolve(),Path(sys.argv[4]).resolve())
