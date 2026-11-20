"""Compare section and program DYNAMIC dependency views on committed class/endian fixtures."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

def sha(data): return hashlib.sha256(data).hexdigest()
class Elf:
    def __init__(self,data):
        self.b=bytearray(data)
        self.order={1:'little',2:'big'}[data[5]]
        self.w={1:4,2:8}[data[4]]
        w=self.w
        self.po=self.get(32 if w==8 else 28)
        self.so=self.get(40 if w==8 else 32)
        self.ps=self.get(54 if w==8 else 42,2)
        self.pn=self.get(56 if w==8 else 44,2)
        self.ss=self.get(58 if w==8 else 46,2)
        self.sn=self.get(60 if w==8 else 48,2)
    def get(self,p,n=None):return int.from_bytes(self.b[p:p+(n or self.w)], self.order)
    def put(self,p,val,n=None):self.b[p:p+(n or self.w)]=val.to_bytes(n or self.w,self.order)
    def programs(self):
        w=self.w
        for i in range(self.pn):
            p=self.po+i*self.ps
            yield self.get(p,4),self.get(p+(8 if w==8 else 4)),self.get(p+(16 if w==8 else 8)),self.get(p+(32 if w==8 else 16)),p
    def sections(self):
        w=self.w
        for i in range(self.sn):
            p=self.so+i*self.ss
            yield self.get(p+4,4),self.get(p+(24 if w==8 else 16)),self.get(p+(32 if w==8 else 20)),self.get(p+(40 if w==8 else 24),4),p
    def rows(self,off,size):
        for p in range(off,off+size-2*self.w+1,2*self.w):
            t=self.get(p)
            if not t:break
            yield t,self.get(p+self.w),p
    def semantic_needed(self,runtime):
        if runtime:
            ds=[(off,size) for k,off,addr,size,p in self.programs() if k==2]
            if not ds:return None
            rows=list(self.rows(*ds[0]))
            addr=next(v for t,v,_ in rows if t==5)
            n=next(v for t,v,_ in rows if t==10)
            off=next(o+addr-a for t,o,a,s,_ in self.programs() if t==1 and a<=addr and addr+n<=a+s)
        else:
            ss=list(self.sections())
            ds=[(o,s,k) for t,o,s,k,p in ss if t==6]
            if not ds:return None
            o,s,k=ds[0]
            _,off,n,_,_=ss[k]
            rows=list(self.rows(o,s))
        pool=self.b[off:off+n]
        return [bytes(pool[v:pool.index(0,v)]).hex() for t,v,_ in rows if t==1]

def observe(repo,tool,root):
    names={'le64':'no-rpath-prebuild/no-rpath-amd64','be64':'endianness/ppc64/main','le32':'no-rpath-prebuild/no-rpath-i386','be32':'no-rpath-prebuild/no-rpath-powerpc'}
    record={'binary':sha(tool.read_bytes()),'cases':{}}
    for arch,file in names.items():
        source=(repo/'tests'/file).read_bytes()
        for case in ('normal','sht-unaligned','aligned-different','pool-different','sectionless','no-pt-dynamic','ff','replacement','two','invalid-needed-index','mixed','mixed-reversed'):
            e=Elf(source);w=e.w
            k,off,sz,link,s=next(r for r in e.sections() if r[0]==6)
            pool=list(e.sections())[link]
            rows=list(e.rows(off,sz))
            _,val,r=next(row for row in rows if row[0]==1)
            needed=e.semantic_needed(False)
            if case=='sht-unaligned':e.put(s+(24 if w==8 else 16),1)
            elif case=='aligned-different':
                copy=(len(e.b)+w-1)//w*w
                e.b.extend(bytes(copy-len(e.b))+bytes(e.b[off:off+sz]))
                e.put(s+(24 if w==8 else 16),copy)
                e.put(copy+r-off+w,val+1)
            elif case=='pool-different':
                copy=len(e.b)
                e.b.extend(bytes(e.b[pool[1]:pool[1]+pool[2]]))
                e.put(pool[4]+(24 if w==8 else 16),copy)
                e.b[copy+val]=ord('Z')
            elif case=='sectionless':
                e.put(40 if w==8 else 32,0);e.put(60 if w==8 else 48,0,2);e.put(62 if w==8 else 50,0,2);e.sn=0
            elif case=='no-pt-dynamic':
                ph=next(p for t,_,_,_,p in e.programs() if t==2);e.put(ph,0,4)
            elif case in ('ff','replacement'):
                raw=b'z\xff\0' if case=='ff' else 'z�\0'.encode()
                i=pool[1]+val;e.b[i:i+len(raw)]=raw
            elif case=='two':
                nextrow=next((r for t,v,r in rows if t==21),None)
                if nextrow is None:continue
                e.put(nextrow,1);e.put(nextrow+w,val+1)
            elif case=='invalid-needed-index':e.put(r+w,pool[2]+20)
            key=f'{arch}/{case}';src=root/(arch+'-'+case);src.write_bytes(e.b)
            info={'source':sha(e.b),'section_seed':file}
            for runtime in (False,True):
                try: v=e.semantic_needed(runtime)
                except (ValueError,IndexError,StopIteration):v='invalid'
                info['runtime' if runtime else 'section']=v
            args=['--print-needed']; dest=root/(arch+'-'+case+'-out')
            if case.startswith('mixed'):
                old=bytes.fromhex(needed[0]).decode(); replace=['--replace-needed',old,old[1:]]
                args=(args+replace if case=='mixed' else replace+args)+['--output',str(dest)]
            p=subprocess.run([tool,*args,src],capture_output=True)
            info.update(exit=p.returncode,printed=p.stdout.hex(),stderr=p.stderr.decode(errors='backslashreplace').strip())
            if dest.exists():
                f=Elf(dest.read_bytes())
                info['output']={'sha':sha(f.b)}
                for rt in (False,True):
                    try: val=f.semantic_needed(rt)
                    except (ValueError,IndexError,StopIteration):val='invalid'
                    info['output']['runtime' if rt else 'section']=val
            assert sha(src.read_bytes())==info['source']
            record['cases'][key]=info
    return record
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ['repo','tool','out']:p.add_argument('--'+name,required=True,type=Path)
    a=p.parse_args();a.out.mkdir(exist_ok=False)
    rec=observe(a.repo.resolve(),a.tool.resolve(),a.out.resolve())
    (a.out/'results.json').write_text(json.dumps(rec,indent=2)+'\n')
