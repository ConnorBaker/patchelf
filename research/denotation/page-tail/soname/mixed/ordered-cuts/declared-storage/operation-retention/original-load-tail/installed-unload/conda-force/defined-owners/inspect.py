"""Inspect ELF64 LE AArch64 test inputs and create a stale-section-index comparator."""
import hashlib, json, struct, subprocess, sys
from pathlib import Path


class Image:
    def __init__(self, path):
        self.data = path.read_bytes()
        r = self.read
        ph, sh = r('QQ', 32)
        pw, pc, sw, sc, ni = r('HHHHH', 54)
        self.ph = [r('IIQQQQQQ', ph + i*pw) for i in range(pc)]
        self.sh = [r('IIQQQQIIQQ', sh + i*sw) for i in range(sc)]
        self.names = [self.string(self.sh[ni][4]+s[0]) for s in self.sh]
        p = next(p for p in self.ph if p[0] == 2)
        self.dt = {}
        for off in range(p[2], p[2]+p[5],16):
            tag, val = r('QQ',off)
            if not tag: break
            self.dt[tag] = val
        self.uses = []
        for role, size in [(7,8),(23,2)]:
            off = self.offset(self.dt[role])
            for i in range(0,self.dt[size],24):
                addr,info,addend = r('QQq',off+i)
                if info >> 32:
                    self.uses.append((role,addr,info & 0xffffffff,info>>32,addend))
        self.versions = {}
        for line in subprocess.check_output(['readelf','--dyn-syms','-W',path],text=True).splitlines():
            a=line.split()
            if len(a)>=8 and a[0].endswith(':') and a[0][:-1].isdigit():
                self.versions[int(a[0][:-1])]=a[7].split('@@')[-1] if '@@' in a[7] else ''
    def read(self,f,o): return struct.unpack_from('<'+f,self.data,o)
    def string(self,o): return self.data[o:self.data.index(0,o)].decode()
    def offset(self,v):
        return next(p[2]+v-p[3] for p in self.ph if p[0]==1 and p[3]<=v<p[3]+p[5])
    def symbol(self,i):
        off = self.offset(self.dt[6])+i*self.dt[11]
        return off,self.read('IBBHQQ',off)


def run(root, ident):
    old,new = (Image(root/(ident+'-'+kind)) for kind in ('original','upstream'))
    assert old.uses == new.uses
    forged=bytearray(new.data)
    result=[]
    lines=[]
    for role,site,kind,i,addend in old.uses:
        (o,a),(p,b) = old.symbol(i),new.symbol(i)
        if a==b: continue
        assert a[:3]+a[4:]==b[:3]+b[4:] and a[3]!=b[3]
        original,target=old.sh[a[3]],new.sh[b[3]]
        name=old.string(old.offset(old.dt[5])+a[0])
        assert name==new.string(new.offset(new.dt[5])+b[0])
        assert old.names[a[3]]==new.names[b[3]] and original[1:4]+original[5:6]==target[1:4]+target[5:6]
        assert old.data[original[4]:original[4]+original[5]]==new.data[target[4]:target[4]+target[5]]
        assert old.versions[i]==new.versions[i]
        assert old.read('H',old.offset(old.dt[0x6ffffff0])+2*i)==new.read('H',new.offset(new.dt[0x6ffffff0])+2*i)
        struct.pack_into('<H',forged,p+6,a[3])
        result.append(dict(site=hex(site),role=role,type=kind,ordinal=i,addend=addend,
                           name=name,version=new.versions[i],value=hex(b[4]),section=old.names[a[3]],
                           old=a[3],new=b[3],staleTarget=new.names[a[3]]))
        lines.append(f'{site:x} {name} {new.versions[i]} {addend}')
    (root/(ident+'-stale')).write_bytes(forged)
    (root/(ident+'.sites')).write_text('\n'.join(lines)+'\n')
    return result

if __name__=='__main__':
    root=Path(sys.argv[1])
    print(json.dumps({i:run(root,i) for i in ('12','36')},indent=2))
