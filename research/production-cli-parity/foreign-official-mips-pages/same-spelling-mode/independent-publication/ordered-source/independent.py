import argparse,gzip,hashlib,json,stat,struct,subprocess,tempfile
from pathlib import Path
def get32(b,i):return struct.unpack_from('<I',b,i)[0]
def put(b,i,n):struct.pack_into('<I',b,i,n)
def original(src,kind):
    b=bytearray(src); sh=get32(b,32); n=struct.unpack_from('<H',b,48)[0]
    dyn=next(sh+i*40 for i in range(n) if get32(b,sh+i*40+4)==6)
    p,size=get32(b,dyn+16),get32(b,dyn+20)
    new=(len(b)+7)//8*8
    b.extend(bytes(new-len(b))+b[p:p+size]);put(b,dyn+16,new)
    assert [get32(b,p+i) for i in [0,8,16]]==[1,1,15]
    if kind=='different-name':
        assert get32(b,new+4)!=get32(b,new+12)
        put(b,new+12,get32(b,new+4))
    if kind!='different-name':
        b[new+8:new+24]=b[new+16:new+24]+b[new+8:new+16]
    if kind=='two-paths':
        put(b,new,15);put(b,new+4,get32(b,p+20))
    if kind=='bad-path':
        put(b,new+12,get32(b,p+20)+1)
    return bytes(b),p+16,new+(16 if kind=='different-name' else 8)
def run(a,d):
    path='research/production-cli-parity/foreign-official-mips-pages/mode-only/native-799efe3a/fixtures/free.elf.gz'
    free=gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show','c72091d75:'+path]))
    output={}
    for ty in ['interleaved','different-name','bad-path','two-paths']:
        b,m,l=original(free,ty)
        for tag in [15,29]:
            for name,editor in [('799',a.old),('b316',a.previous),('candidate',a.new)]:
                src=d/'input';dst=d/'existing';sentinel=b'untouched-output';dst.write_bytes(sentinel);dst.chmod(0o640)
                src.write_bytes(b)
                p=subprocess.run([editor,*(['--force-rpath'] if tag==15 else []),'--set-rpath','/nonexistent','--output',dst,src],capture_output=True)
                after=dst.read_bytes();ok=name=='candidate' and ty in ['interleaved','different-name']
                expect=bytearray(b)
                for j in (l,m):put(expect,j,tag)
                assert (p.returncode==0)==ok and after==(expect if ok else sentinel),(ty,tag,name,p.stderr)
                assert src.read_bytes()==b and stat.S_IMODE(dst.stat().st_mode)==0o640
                output[f'{ty}/{tag}/{name}']={'source':hashlib.sha256(b).hexdigest(),'rc':p.returncode,'error':p.stderr.decode().strip(),'output':hashlib.sha256(after).hexdigest(),'changed':[i for i,(x,y) in enumerate(zip(b,after)) if x!=y] if ok else None}
    return output
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for n in ['repo','old','previous','new','report']:p.add_argument('--'+n,required=True,type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as s:res=run(a,Path(s))
    a.report.write_text(json.dumps(res,indent=2)+'\n')
