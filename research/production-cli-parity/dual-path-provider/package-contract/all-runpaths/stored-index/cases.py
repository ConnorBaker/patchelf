"""Run stored-index edits through the actual constructor and the moved ELF."""
import hashlib,json,os,shutil,struct,subprocess as sp,sys,tempfile
from pathlib import Path
sdk,runner=map(Path,sys.argv[1:3])
store=Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib')
wanted=b'$ORIGIN/../lib'
def run(*args,**kw):return sp.run(args,capture_output=True,check=True,**kw)
def tables(b):
    s=struct.unpack_from('<Q',b,40)[0]; z,n=struct.unpack_from('<HH',b,58)
    sh=[struct.unpack_from('<IIQQQQIIQQ',b,s+z*j) for j in range(n)]
    dy,=[a for a in sh if a[1]==6]; st=sh[dy[6]]
    rows=[]
    for i in range(dy[4],dy[4]+dy[5],16):
        t,v=struct.unpack_from('<QQ',b,i)
        if not t:break
        rows.append((i,t,v))
    return rows,s+z*dy[6]+24,st[4],st[5]
def runtimePool(b):
    off=struct.unpack_from('<Q',b,32)[0];stride,count=struct.unpack_from('<HH',b,54)
    ps=[struct.unpack_from('<IIQQQQQQ',b,off+j*stride) for j in range(count)]
    dyn,=[p for p in ps if p[0]==2]
    entries={}
    for pos in range(dyn[2],dyn[2]+dyn[5],16):
        t,v=struct.unpack_from('<QQ',b,pos)
        if t==0:break
        entries[t]=v
    base,size=entries[5],entries[10]
    load,=[p for p in ps if p[0]==1 and p[3]<=base and base+size<=p[3]+p[5]]
    at=load[2]+base-load[3]
    return b[at:at+size]

def info(b):
    rs,_,pool,_=tables(b)
    return [(t,b[pool+k:b.index(0,pool+k)].decode()) for i,t,k in rs if t in [1,14,15,29]]
with tempfile.TemporaryDirectory() as td:
    root=Path(td);pkg=root/'pkg';ext=root/'external';ext.mkdir()
    for d in (pkg/'lib',pkg/'bin'):d.mkdir(parents=True)
    for d,value in [(pkg/'lib',11),(ext,22)]:
        run('cc','-shared','-fPIC','-nostdlib','-Wl,-soname,libstoredidx.so','-o',d/'libstoredidx.so','-xc','-',
            input=f'int selected(void){{return {value};}}'.encode())
    shutil.copyfile(store/'libc.so.6',pkg/'lib/libc.so.6')
    src=root/'source'
    prior='q'*64+'$ORIGIN/../lib'
    run('cc','-o',src,'-xc','-','-L'+str(pkg/'lib'),'-lstoredidx','-Wl,--dynamic-linker,'+str(store/'ld-linux-aarch64.so.1'),
        '-Wl,-rpath,'+prior,input=b'extern int selected(void); int main(void){return selected();}')
    original=src.read_bytes();rs,h,st,length=tables(original);i,_,idx=next(r for r in rs if r[1]==29)
    split=bytearray(original);split[st+idx:st+idx+len(prior)+1]=b'old\0'.ljust(len(prior)+1,b'x')
    def poolCase(lhs,rhs):
        raw=bytearray(split); extra=bytearray(raw[st:st+length])
        for buf,start,pos in [(raw,st,lhs),(extra,0,rhs)]:buf[start+idx+pos:start+idx+pos+len(wanted)+1]=wanted+b'\0'
        struct.pack_into('<Q',raw,h,len(raw));raw.extend(extra)
        return bytes(raw)
    conflict=poolCase(8,34);shared=poolCase(8,8)
    # Independent pool backings can differ on a byte outside all elected strings.
    a=bytearray(shared);a[-length+idx+33]=ord('z');shared=bytes(a)
    dup=bytearray(original);term=rs[-1][0]+16
    assert struct.unpack_from('<QQ',dup,term+16)==(0,0)
    struct.pack_into('<QQ',dup,term,29,idx)
    no=bytearray(original);struct.pack_into('<Q',no,i,21)
    pkg.rename(root/'moved');exe=root/'moved/bin/main'
    report={}; out=root/'out'; clean={'LC_ALL':'C'};competing={**clean,'LD_LIBRARY_PATH':str(ext)}
    for key,b,data,wantok in [('suffix',original,wanted,True),('same',original,prior.encode(),True),
        ('duplicate',dup,wanted,True),('equal-index-split',shared,wanted,True),('different-index-split',conflict,wanted,False),
        ('absent-row',no,wanted,False),('empty',original,b'',True),('missing',original,b'never-present',False)]:
        src.write_bytes(b); out.write_bytes(b'sentinel')
        r=sp.run([sdk/'lean','--run',runner,src,data.decode(),out],capture_output=True)
        assert (r.returncode==0)==wantok,(key,r.stderr,r.stdout)
        rows,_,ps,sz=tables(b)
        res={'old':info(b),'source_sha':hashlib.sha256(b).hexdigest(),'status':r.returncode,'error':r.stderr.decode().strip()}
        if key.endswith('split'):
            res['indices']=[[n for n in range(sz) if bs[n:n+len(data)+1]==data+b'\0'] for bs in [runtimePool(b),b[ps:ps+sz]]]
            if key=="different-index-split":
                m,l=res["indices"];assert len(m)==len(l)==1 and m!=l
                res["one_word_alternatives"]=[]
                for code in m+l:
                    # Reopen from fresh program headers and independently from the section link.
                    y=bytearray(b);struct.pack_into('<QQ',y,i,15,code)
                    loaded=runtimePool(y);mname=bytes(loaded[code:loaded.index(0,code)]).decode()
                    lname=info(y)[-1][1]
                    assert (mname==wanted.decode())!=(lname==wanted.decode())
                    res["one_word_alternatives"].append([code,mname,lname])
        if wantok:
            y=out.read_bytes();before=info(b); after=info(y)
            last=max(j for j,(t,_) in enumerate(before) if t in [15,29])
            assert after==[(15,data.decode() if j==last else v) if t in [15,29] else (t,v) for j,(t,v) in enumerate(before)]
            res.update(after=after,changed=[j for j,(x,z) in enumerate(zip(b,y)) if x!=z],out_sha=hashlib.sha256(y).hexdigest())
            if data==wanted:
                def guests(image):
                    exe.write_bytes(image);exe.chmod(0o755)
                    return [sp.run([exe],env=e,capture_output=True).returncode for e in [clean,competing]]
                res['guests_before']=guests(b);res['guests_after']=guests(y)
                assert res['guests_before']==[127,22] and res['guests_after']==[11,11],res
                src.write_bytes(y)
                run(sdk/'lean','--run',runner,src,data.decode(),out)
                assert out.read_bytes()==y
        else:assert out.read_bytes()==b'sentinel'
        report[key]=res
    print(json.dumps(report,indent=2))
