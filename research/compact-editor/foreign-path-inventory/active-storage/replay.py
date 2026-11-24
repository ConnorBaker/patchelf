"""Compare file-origin translation with the ELF consumers on eight upstream inputs."""
import argparse, hashlib, json, os, shutil, struct, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
JOINT = HERE.parents[1] / 'armhf-interpreter-prefix/joint-placement/powerpc'
sys.path.insert(0, str(JOINT))
from cases import INTERP, RUNPATH, cases

SOURCE = '2b4b49d36b62690860414dd127f567be4f1f3208'
digest = lambda b: hashlib.sha256(b).hexdigest()

class ELF:
    def __init__(self, b):
        self.b = b
        self.order = '<' if b[5] == 1 else '>'
        self.word = 'I' if b[4] == 1 else 'Q'
        self.width = struct.calcsize(self.word)
        self.hpos = 28 if self.width == 4 else 32
        self.ph, self.sh = self.read(self.word*2, self.hpos)
        self.eh, self.pe, pn, self.se, sn, names = self.read('6H', self.hpos+2*self.width+4)
        self.pfmt = '8I' if self.width == 4 else '2I6Q'
        self.sfmt = '10I' if self.width == 4 else '2I4Q2I2Q'
        self.ps = []
        for i in range(pn):
            p = self.read(self.pfmt,self.ph+i*self.pe)
            self.ps.append((p[0],p[6],*p[1:6],p[7]) if self.width==4 else p)
        self.ss = [self.read(self.sfmt,self.sh+i*self.se) for i in range(sn)]
        table = self.ss[names][4]
        self.named = {b[table+s[0]:b.index(0,table+s[0])].decode():s for s in self.ss}

    def read(self, fmt, pos):
        return struct.unpack_from(self.order+fmt, self.b, pos)

    def body(self, name):
        row = self.named[name]
        return self.b[row[4]:row[4]+row[5]]

    def mapped(self, va, size, page):
        # Kernel page election; an entire query must be contiguous and file-backed.
        elected = None
        for kind,flags,off,base,_,filesz,memsz,align in self.ps:
            if kind!=1: continue
            start = base//page*page
            end = (base+memsz+page-1)//page*page
            if start<=va<end:
                assert va+size<=end and flags&4
                elected = off+(va-base)
                assert elected>=0 and elected+size<=len(self.b)
                assert memsz==filesz or va+size<=base+filesz
        assert elected is not None
        return self.b[elected:elected+size]

    def rows(self, raw):
        rows = list(struct.iter_unpack(self.order+self.word*2,raw))
        return rows[:next(i for i,(t,v) in enumerate(rows) if t==0)]

    def inspect(self, previous=None, front=False):
        ph,dyn,interp=(next(p for p in self.ps if p[0]==kind) for kind in (6,2,3))
        rows=self.rows(self.body('.dynamic'))
        tags=dict(rows)
        pool=self.body('.dynstr')
        assert len(pool)==tags[10] and self.named['.dynstr'][3]==tags[5]
        name=lambda i: pool[i:pool.index(0,i)].decode()
        syms=self.named['.dynsym']
        symbols=[name(self.read('I',j)[0]) for j in range(syms[4],syms[4]+syms[5],syms[9])]
        for page in [4096,8192,16384,32768,65536]:
            assert self.mapped(ph[3],ph[5],page)==self.b[self.ph:self.ph+len(self.ps)*self.pe]
            assert self.mapped(dyn[3],dyn[5],page)==self.body('.dynamic')
            assert self.mapped(tags[5],len(pool),page)==pool
            assert self.mapped(tags[6],syms[5],page)==self.body('.dynsym')
            assert self.mapped(interp[3],interp[5],page)==self.body('.interp')==self.b[interp[2]:interp[2]+interp[5]]
        if previous:
            delta=len(self.b)-len(previous.b)
            first=True
            for p,q in zip(previous.ps,self.ps,strict=True):
                assert p[:2]==q[:2] and p[-1]==q[-1]
                if p[0]==1:
                    if first:
                        assert q[2:7]==(0,p[3]-delta,p[4]-delta,p[5]+delta,p[6]+delta)
                        first=False
                    else: assert q[2:7]==(p[2]+delta,*p[3:7])
            oldrows=[(t,tags[t] if t in (5,10) else v) for t,v in previous.rows(previous.body('.dynamic'))]
            added=[(29,len(previous.body('.dynstr')))]
            assert rows==(added+oldrows if front else oldrows+added)
            assert pool==previous.body('.dynstr')+RUNPATH.encode()+b'\0'
            assert self.body('.interp')==INTERP.encode()+b'\0'
            for n,s in previous.named.items():
                if n not in ('.interp','.dynamic','.dynstr') and s[1]!=8:
                    assert self.body(n)==previous.body(n) and self.named[n][3]==s[3]
        return dict(phdr=ph[3],dynamic=dyn[3],symtab=tags[6],strtab=tags[5],symbols=symbols,
                    paths=[name(v) for t,v in rows if t==29],needed=[name(v) for t,v in rows if t==1])

def translate(e, front=False):
    i = next(i for i,p in enumerate(e.ps) if p[0]==1)
    first = e.ps[i]
    step=max([65536]+[p[-1] for p in e.ps]+[s[-2] for s in e.ss])
    assert first[2]==0 and first[3]%step==0 and first[1]==5 and e.named['.dynstr'][8]==1
    assert all(step%p[-1]==0 for p in e.ps if p[-1])
    assert e.read('H',16)[0] in (2,3)
    if first[3]<=step: return None
    data=bytearray(e.b)
    header=bytearray(e.b[:e.eh])
    pack=lambda buf,fmt,off,*values: struct.pack_into(e.order+fmt,buf,off,*values)
    pack(header,e.word*2,e.hpos,e.ph+step,e.sh+step)
    interp=INTERP.encode()+b'\0'
    pool=e.body('.dynstr')+RUNPATH.encode()+b'\0'
    fresh=first[3]-step
    at=e.eh
    fields={'.interp':(fresh+at,at,len(interp)),'.dynstr':(fresh+at+len(interp),at+len(interp),len(pool))}
    assert at+len(interp)+len(pool)<=step
    for j,(kind,flags,off,va,pa,fs,ms,a) in enumerate(e.ps):
        if j==i: va,pa,fs,ms=va-step,pa-step,fs+step,ms+step
        elif kind==3:
            va,off,fs=fields['.interp']
            pa,ms=va,fs
        elif fs or ms: off+=step
        p=(kind,off,va,pa,fs,ms,flags,a) if e.width==4 else (kind,flags,off,va,pa,fs,ms,a)
        pack(data,e.pfmt,e.ph+j*e.pe,*p)
    for j,s in enumerate(e.ss):
        row=list(s)
        if s[1]: row[4]+=step
        for n,f in fields.items():
            if s==e.named[n]: row[3:6]=f
        pack(data,e.sfmt,e.sh+j*e.se,*row)
    dyn=e.named['.dynamic']
    pos=dyn[4]
    rows=e.rows(e.body('.dynamic'))
    assert all(t not in (15,29) for t,v in rows) and (len(rows)+2)*2*e.width<=dyn[5]
    for j,(t,v) in enumerate(rows):
        if t in (5,10): pack(data,e.word,pos+e.width*(2*j+1),fields['.dynstr'][0 if t==5 else 2])
    stride=2*e.width
    if front:
        data[pos+stride:pos+(len(rows)+1)*stride]=data[pos:pos+len(rows)*stride]
    added=pos if front else pos+len(rows)*stride
    pack(data,2*e.word,added,29,len(e.body('.dynstr')))
    pack(data,2*e.word,pos+(len(rows)+1)*stride,0,0)
    return (header+interp+pool).ljust(step,b'\0')+data

def subscriber(source, va):
    e=ELF(source)
    data=bytearray(source)
    sy=e.named['.symtab']
    obj,=[i for i in range(sy[4],sy[4]+sy[5],sy[9])
          if e.read('2I',i+4)==(0x1000001f,1) and e.read('H',i+14)==(0xfff1,)]
    struct.pack_into('>I',data,obj+4,va)
    entry=e.read('I',24)[0]
    code,=[p[2]+entry-p[3] for p in e.ps if p[0]==1 and p[3]<=entry<p[3]+p[5]]
    # lis r4,ha(va); lbz r3,lo(va)(r4); exit(r3).
    struct.pack_into('>4I',data,code,0x3c800000+((va+32768)>>16),0x88640000+(va&65535),0x38000001,0x44000002)
    return data

def binutils(input_bytes):
    with tempfile.NamedTemporaryFile() as f:
        f.write(input_bytes)
        f.flush()
        run=lambda *args: subprocess.check_output(['readelf',*args,f.name],text=True,env={'LC_ALL':'C','PATH':os.defpath})
        # readelf -D elects the dynamic data. Compare its relocation and symbol names.
        return (run('-D','--dyn-syms','-W'),[x.strip() for x in run('-rDW').splitlines() if 'R_' in x])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('ld','libc','qemu'): parser.add_argument('--'+name,type=Path,required=True)
    a=parser.parse_args()
    assert digest(a.qemu.read_bytes())=='27332630306a915dbc536882987274a3ccfd301aa6f798c1c74c58ae41a28e64'
    assert digest(a.ld.read_bytes())=='c2746c24ee642a62ae885782890669c7323e3c2000a9d26d4e223dfaee44e7de'
    assert digest(a.libc.read_bytes())=='c0e1db47addb1f3981160672384d4f4f0f18a9d3c8a37db0fe06682288b4742d'
    get=lambda name: subprocess.check_output(['git','-C',REPO,'show',f'{SOURCE}:tests/no-rpath-prebuild/no-rpath-{name}'])
    old_result=json.loads((HERE.parent/'result.json').read_text())['sources']
    out={}
    for name,r in old_result.items():
        raw=get(name)
        assert digest(raw)==r['sha256']
        e=ELF(raw)
        old=e.inspect()
        b=translate(e)
        info=dict(original=digest(raw),base=next(p[3] for p in e.ps if p[0]==1),status='prefix unavailable')
        if b:
            final=ELF(b).inspect(e)
            for field in ('phdr','dynamic','symtab','symbols','needed'): assert old[field]==final[field]
            head=translate(e,front=True)
            ELF(head).inspect(e,front=True)
            assert binutils(raw)==binutils(b)==binutils(head)
            info.update(front=digest(head),status='decoded',output=digest(b),file_size=len(b),phdr=old['phdr'],dynamic=old['dynamic'],
                        symtab=old['symtab'],strtab=[old['strtab'],final['strtab']],symbols=len(old['symbols']),needed=final['needed'])
        out[name]=info
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        (d/'lib').mkdir()
        (d/'foo').mkdir()
        shutil.copyfile(a.ld,d/'lib/ld.so.1')
        (d/'lib/ld.so.1').chmod(0o755)
        (d/INTERP[1:]).symlink_to('ld.so.1')
        shutil.copyfile(a.libc,d/'foo/libc.so.6')
        guests={}
        sources={n:b for n,b,_ in cases(get('powerpc'),get('pie-powerpc')) if n in ('secure','implicit-got','branch-registered')}
        stock=ELF(sources['secure'])
        row,ph=next((i,p) for i,p in enumerate(stock.ps) if p[0]==6)
        for offset in (1,2):
            sources['phdr-file-byte-'+str(offset)]=subscriber(sources['branch-registered'],ph[3]+row*stock.pe+4+offset)
        debug=next(i for i,(t,_) in enumerate(stock.rows(stock.body('.dynamic'))) if t==21)
        sources['live-debug-slot']=subscriber(sources['branch-registered'],stock.named['.dynamic'][3]+debug*8+4)
        for n,b in sources.items():
            trace={}
            for key,data in [('old',b),('out',translate(ELF(b))),('head',translate(ELF(b),front=True))]:
                f=d/'guest'
                f.write_bytes(data)
                f.chmod(0o755)
                def run(*args):
                    p=subprocess.run([a.qemu,'-L',d,*args,f],capture_output=True,env={'LC_ALL':'C','PATH':os.defpath},timeout=10)
                    return p.returncode,p.stdout.decode().strip(),p.stderr.decode().strip()
                env=['-E','LD_LIBRARY_PATH=/foo'] if key=='old' else []
                if key=='old' and n=='secure':
                    rc,_,err=run()
                    assert rc==127 and 'libc.so.6' in err
                runs=[run(*env),run(*env,'-E','LD_BIND_NOW=1')]
                if key=='out' and n=='secure':
                    rc,stdout,_=run('-E','LD_SHOW_AUXV=1')
                    marked=[l.split()[-1] for l in stdout.splitlines() if l.startswith('AT_PHDR:')]
                    assert rc==0 and len(marked)==1 and int(marked[0],16)==out['powerpc']['phdr']
                trace[key]=[r[:2] for r in runs]
            if n=='phdr-file-byte-1':
                assert trace['old']==[(0,''),(0,'')] and trace['out']==trace['head']==[(1,''),(1,'')]
            elif n=='live-debug-slot':
                assert trace['old']==trace['out'] and all(rc>0 for rc,_ in trace['old']) and trace['head']==[(0,''),(0,'')],trace
            else:
                assert trace['old']==trace['out']==trace['head'], (n,trace)
            guests[n]=dict(source=digest(b),terminal=digest(translate(ELF(b))),front=digest(translate(ELF(b),front=True)),observed=trace)
        assert guests['secure']['observed']['out'][0]==(0,'Hello world'), guests
        assert [r[0] for r in guests['implicit-got']['observed']['out']]==[1,0]
        assert [r[0] for r in guests['branch-registered']['observed']['out']]==[52,52]
        out['running_ppc']=guests
    print(json.dumps(out,indent=2))
if __name__=='__main__': main()
