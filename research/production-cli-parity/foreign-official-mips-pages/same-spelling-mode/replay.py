"""Replay on four supplied original files. Inputs and all output paths remain distinct."""
import argparse, gzip, hashlib, json, os, struct, subprocess, tempfile
from pathlib import Path
def run(*xs):
    p=subprocess.run(xs,capture_output=True)
    return p.returncode,p.stdout,p.stderr
def sha(s): return hashlib.sha256(s).hexdigest()
def records(b):
    sh=struct.unpack_from('<I',b,32)[0]
    n=struct.unpack_from('<H',b,48)[0]
    return [(sh+i*40,struct.unpack_from('<10I',b,sh+i*40)) for i in range(n)]
def roots(b):
    h,dyn=next((p,h) for p,h in records(b) if h[1]==6)
    return h,dyn[4],dyn[5]
def slots(b,pos,n):
    for p in range(pos,pos+n,8):
        k,v=struct.unpack_from('<II',b,p)
        if k==0: break
        if k in (15,29):yield p,k,v
def prog(b):
    start=struct.unpack_from('<I',b,28)[0]
    count=struct.unpack_from('<H',b,44)[0]
    return [(start+32*i,struct.unpack_from('<8I',b,start+i*32)) for i in range(count)]
def view(b):
    _,p,n=roots(b)
    _,ph=next((p,h) for p,h in prog(b) if h[0]==2)
    return [[list(r) for r in slots(b,q,s)] for q,s in [(p,n),(ph[1],ph[4])]]
def prepare(b,kind):
    b=bytearray(b); hdr,p,n=roots(b); [(cell,k,ix)]=slots(b,p,n)
    if kind.startswith('split'):
        dest=(len(b)+7)//8*8
        b.extend(bytes(dest-len(b))+b[p:p+n])
        struct.pack_into('<I',b,hdr+16,dest)
        if kind=='split-order':
            c=dest+cell-p
            b[c:c+16]=b[c+8:c+16]+b[c:c+8]
        if kind=='split-different':
            struct.pack_into('<I',b,dest+cell-p+4,ix+1)
    elif kind=='cache':
        _,ph=next((q,h) for q,h in prog(b) if h[0]==4)
        note=struct.pack('<III',6,16,0x63a86cb6)+b'NixOS\0\0\0'+bytes(16)
        b[ph[1]:ph[1]+len(note)]=note
    elif kind in ('watch-low','watch-high'):
        q,_=next((q,h) for q,h in prog(b) if h[0]==0)
        i=cell+int(kind=='watch-high')
        struct.pack_into('<8I',b,q,0x6ffea000,i,0x400000+i,0x400000+i,1,1,4,1)
    elif kind=='two-active':
        q=next(q for q in range(p,p+n,8) if b[q:q+4]==bytes(4))
        struct.pack_into('<II',b,q,15,ix)
    return bytes(b)
def main(t):
    srcs={p.name:p for p in sorted(args.fixtures.iterdir()) if p.is_file() and p.name in ['free.elf','occupied.elf','provider.elf.prepared','provider.elf.occupied']}
    assert len(srcs)==4
    original=srcs['free.elf'].read_bytes()
    for kind in ['split-order','split-different','watch-low','watch-high','two-active','cache']:
        s=t/kind;s.write_bytes(prepare(original,kind));srcs[kind]=s
    main_copy=t/'installed-main';main_copy.write_bytes(original);main_copy.chmod(0o755)
    incount=t/'counted';incount.write_bytes(b'/nonexistent\0Q')
    out=[]
    for name,s in srcs.items():
        source=s.read_bytes()
        for who,editor in [('candidate',args.editor),('upstream',args.reference)]:
            inp=s
            for op,flags in [('forward',[]),('repeat',[]),('reverse',['--force-rpath']),('repeat-reverse',['--force-rpath']),('tail',[])]:
                if op=='tail': inp=s
                before=inp.read_bytes(); dest=t/f'{name}-{who}-{op}';dest.write_bytes(b'sentinel')
                operand=('@'+str(incount)) if op=='tail' else '/nonexistent'
                rc,stdout,err=run(editor,*flags,'--set-rpath',operand,'--output',dest,inp)
                data=dest.read_bytes()
                row=dict(source=name,tool=who,op=op,rc=rc,input=sha(before),output=sha(data),size=len(data),diagnostic=err.decode(errors='replace'))
                if rc:
                    row['sentinel']=data==b'sentinel'
                    out.append(row)
                    if op=='forward': break
                    continue
                paths=view(data); changes=[i for i,(x,y) in enumerate(zip(before,data)) if x!=y]
                row.update(tables=paths,diffs=changes if len(changes)<15 and len(data)==len(before) else len(changes),countedPayload=incount.read_bytes() in data)
                lib=t/'libs';lib.mkdir(exist_ok=True)
                for libname in ['libfoo','libbar']:
                    payload=gzip.decompress(subprocess.check_output(['git','-C',args.repository,'show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+libname+'.gz']))
                    (lib/(libname+'.so')).write_bytes(data if name.startswith('provider') and libname=='libfoo' else payload)
                exe=(main_copy if name.startswith('provider') else dest)
                exe.chmod(0o755)
                qrc,_,qerr=run(args.qemu,'-L',args.sysroot,'-E','LD_LIBRARY_PATH='+str(lib),exe)
                row.update(guest=qrc,guestError=qerr.decode(errors='replace'))
                if name in list(srcs)[:4] and op!='tail' and who=='candidate':
                    assert qrc==46 and len(data)==len(before) and all(len(r)==1 and r[0][1]==(15 if flags else 29) for r in paths),(name,op,row)
                out.append(row);inp=dest
            assert source==s.read_bytes()
    index={(r['source'],r['tool'],r['op']):r for r in out}
    for name in ('free.elf','occupied.elf','provider.elf.prepared','provider.elf.occupied'):
        for op in ('forward','repeat','reverse','repeat-reverse'):
            left=index[name,'candidate',op];right=index[name,'upstream',op]
            assert (left['rc'],left['guest'],left['output'])==(0,46,right['output'])
            if op.startswith('repeat'):assert left['input']==left['output']
        assert index[name,'candidate','reverse']['output']==sha(srcs[name].read_bytes())
        assert index[name,'candidate','tail']['countedPayload']
    assert index['split-order','candidate','forward']['diffs']==[556,71448]
    assert index['split-order','upstream','forward']['diffs']==[71448]
    for name in ('split-different','two-active','cache','watch-low'):
        assert index[name,'candidate','forward']['sentinel']
    assert index['watch-high','candidate','forward']['diffs']==[556]
    return out
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for n in ['fixtures','editor','reference','repository','qemu','sysroot','report']: a.add_argument('--'+n,required=True,type=Path)
    args=a.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        results=main(Path(tmp))
    args.report.write_text(json.dumps(results,indent=2)+'\n')
