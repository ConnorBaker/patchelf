"""First NODEFLIB on GNU-linked shared libraries, original bytes and actual default-provider search."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[7]/"editor/tests"))
from comparison import library,sections,run
from nodeflib_formats import FLAGS1,NODEFLIB

def words(data):
    start=struct.unpack_from("<Q",data,32)[0]
    width,count=struct.unpack_from("<HH",data,54)
    dyn,=[p for p in struct.iter_unpack("<II6Q",data[start:start+width*count]) if p[0]==2]
    seen=[]
    for off in range(dyn[2],dyn[2]+dyn[5],16):
        tag,value=struct.unpack_from("<QQ",data,off)
        seen.append((tag,value,off))
        if not tag: return seen,8,"little"
    raise AssertionError("missing NULL in PT_DYNAMIC")

KEEP="--no-clobber-old-sections"
OP="--no-default-lib"
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def check(d,old,new,cpp):
    env={k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    private=d/"private";private.mkdir()
    library(private/"libz.so.1",'const char *zlibVersion(void){return "private";}',"-Wl,-soname,libz.so.1")
    probe=d/"guest"
    run(["cc","-x","c","-","-ldl","-o",probe], data="""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
int main(int n,char **v){
  void *h=dlopen(v[1],RTLD_NOW);
  if(!h){puts(dlerror());return 1;}
  const char *(*a)(void)=dlsym(h,"answer");
  uintptr_t *cell=dlsym(h,"subscriber");
  Dl_info z;
  if(!a || !cell || !dladdr(dlsym(h,"zlibVersion"),&z))return 2;
  printf("%s %s %lu\\n",a(),z.dli_fname,(unsigned long)*cell);return 0;
}""")
    def guest(f,enabled,which):
        alt=which=="private"
        proc=run([probe,f],env={**env,**({"LD_LIBRARY_PATH":str(private)} if alt else {})},ok=False)
        if enabled and which=="system":
            assert proc.returncode==1 and "libz.so.1" in proc.stdout,(f,proc)
            return None
        value,path,cell=proc.stdout.strip().split()
        assert (value=="private" and path==str(private/"libz.so.1")) if which!="system" else (value.startswith("1.") and "/lib" in path),proc
        return int(cell)
    def win(b):
        _,_,rows=sections(b)
        dyn=next(s for s in rows if s[1]==6)
        return dyn,rows[dyn[6]],rows
    def exe(tool,flags,src,dst):
        dst.write_bytes(b"sentinel")
        result=run([tool,*flags,"--output",dst,src],ok=False)
        if result.returncode: assert dst.read_bytes()==b"sentinel"
        return result
    for tool in (old,new,cpp): print(tool.name,digest(tool))
    for slots,path in [(0,False),(5,False),(0,True),(5,True)]:
        src=d/f"original-{slots}-{path}.so"
        library(src,'extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();} unsigned long subscriber=42;',
                f"-Wl,-z,lazy,--spare-dynamic-tags={slots},--no-as-needed",*(["-Wl,-rpath,$ORIGIN/unavailable"] if path else []),"-L"+str(private),"-l:libz.so.1")
        orig=src.read_bytes(); rs,w,_=words(orig);dt,st,sht=win(orig)
        assert dt[5]//(2*w)-len(rs)==slots and all(t!=FLAGS1 for t,_,_ in rs)
        assert guest(src,False,"system")==guest(src,False,"private")==42
        winners={}
        for label,tool in (("selected",old),("trial",new),("upstream",cpp)):
            for keep in [False,True]:
                out=d/(label+".so");args=([KEEP] if keep else [])+[OP]
                result=exe(tool,args,src,out)
                if label=="selected" and (keep or slots==0):
                    assert result.returncode and not result.stdout,(result,slots)
                    print(label,"keep",keep,"spare",slots,"prior path",path,result.stderr.strip());continue
                assert result.returncode==0 and not result.stdout and not result.stderr,(label,result)
                data=out.read_bytes();fresh,_,_=words(data)
                assert [(t,v) for t,v,_ in fresh if t==FLAGS1]==[(FLAGS1,NODEFLIB)]
                if label!="upstream": assert [(t,v) for t,v,_ in fresh]==[(FLAGS1,NODEFLIB)]+[(t,v) for t,v,_ in rs]
                assert guest(out,True,"system") is None and guest(out,True,"private")==42
                shown=d/"shown.so"
                printed=exe(tool,["--print-needed",*args],src,shown)
                assert printed.returncode==0 and printed.stdout=="libz.so.1\n" and shown.read_bytes()==data
                winners[label,keep]=data
                if keep:
                    assert all(data[s[4]:s[4]+s[5]]==orig[s[4]:s[4]+s[5]] for s in (dt,st))
                stamp=1012345678000000000; os.utime(out,ns=(stamp,stamp))
                assert not run([tool,*args,out]).stdout
                assert out.read_bytes()==data and out.stat().st_mtime_ns==stamp
                print(label,"keep",keep,"spare",slots,"prior path",path,"active",dt[4],"to",win(data)[0][4],"default blocked, private works, repeat unchanged")
        if slots: assert winners["selected",False]==winners["trial",False]
        first=d/"first-issue.so";first.write_bytes(winners["trial",True])
        for label,tool in (("trial",new),("upstream",cpp)):
            out=d/"with-path.so";result=exe(tool,["--set-rpath","$ORIGIN/private"],first,out)
            if result.returncode:
                assert not path and slots==0 and label=="trial",result
                print("after first FLAGS, SET",label,"prior path",path,"spare",slots,result.stderr.strip())
            else:
                assert guest(out,False,"embedded")==42
                assert run([tool,"--print-rpath",out]).stdout=="$ORIGIN/private\n"
                preserved=all(out.read_bytes()[s[4]:s[4]+s[5]]==orig[s[4]:s[4]+s[5]] for s in (dt,st))
                print("after first FLAGS, SET",label,"prior path",path,"spare",slots,"embedded private works, old DYNAMIC/pool",preserved)
        for label,tool in (("selected",old),("trial",new),("upstream",cpp)):
            for keep in [False,True]:
                histories=[]
                for pair in ([OP,"--set-rpath","$ORIGIN/private"],["--set-rpath","$ORIGIN/private",OP]):
                    out=d/"compound.so"
                    call=exe(tool,([KEEP] if keep else [])+pair,src,out)
                    histories.append((call.returncode,call.stderr,out.read_bytes()))
                    if not call.returncode:
                        assert guest(out,False,"embedded")==42
                        assert [v for t,v,_ in words(out.read_bytes())[0] if t==FLAGS1]==[NODEFLIB]
                assert histories[0]==histories[1]
                print("combined SET and FLAGS",label,"keep",keep,"prior path",path,"spare",slots,
                      histories[0][0],histories[0][1].strip())
        if slots or path: continue
        for page in (4096,65536):
            out=d/"page.so"
            result=exe(new,["--page-size",str(page),KEEP,OP],src,out)
            assert result.returncode==0,result.stderr
            assert guest(out,True,"system") is None and guest(out,True,"private")==42
            print("explicit page",page,"new DYNAMIC at",win(out.read_bytes())[0][4])
        # The user of this original physical word reads it after glibc has
        # added the load address. Its disk value would survive either edit.
        tag,idx,pos=next(r for r in rs if r[0]==5)
        for delta in (0,w):
            changed=bytearray(orig)
            for sym in (s for s in sht if s[1] in (2,11)):
                names=sht[sym[6]][4]
                at,=[i for i in range(sym[4],sym[4]+sym[5],sym[9]) if changed.startswith(
                    b"subscriber\0",names+struct.unpack_from("<I",changed,i)[0])]
                struct.pack_into("<HQQ",changed,at+6,sht.index(dt),dt[3]+pos-dt[4]+delta,w)
            inp=d/"attached.so";inp.write_bytes(changed)
            prior=guest(inp,False,"private")
            if delta: assert prior!=idx
            else: assert prior==tag
            out=d/"attached-out.so"
            result=exe(new,[KEEP,OP],inp,out)
            if delta:
                assert result.returncode and "retained reader observes changed startup value" in result.stderr,(delta,result,prior)
            else:
                assert not result.returncode and guest(out,True,"private")==prior
            print("subscriber","adjusted STRTAB value" if delta else "STRTAB tag",result.returncode,result.stderr.strip())
if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp),*(Path(a).resolve() for a in sys.argv[1:]))
