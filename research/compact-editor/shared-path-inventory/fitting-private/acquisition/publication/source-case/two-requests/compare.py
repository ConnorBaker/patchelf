"""Run from any directory, arguments: editor [editor ...]. GNU Linux ELF64 LE."""
import argparse, os, struct, subprocess as sp, sys, tempfile
from pathlib import Path

OLD, NEW, SHORT = b"prefix-libvalue.so", b"libvalue.so", b"$ORIGIN/new"
def run(args, cwd, **kw):
    return sp.run(args, cwd=cwd, stdout=sp.PIPE, stderr=sp.PIPE, check=True, **kw).stdout

def inspect(path):
    b = path.read_bytes()
    off, = struct.unpack_from("<Q", b, 40)
    step,n,k = struct.unpack_from("<HHH", b, 58)
    ss = [struct.unpack_from("<II4QII2Q", b, off+j*step) for j in range(n)]
    def z(b,i): return b[i:b.index(0,i)]
    by = {z(b,ss[k][4]+s[0]):s for s in ss}
    dyn, ps, vs = (by[key] for key in (b".dynamic",b".dynstr",b".gnu.version_r"))
    assert ss[dyn[6]] == ss[vs[6]] == ps
    pool = b[ps[4]:ps[4]+ps[5]]
    rows = list(struct.iter_unpack("<QQ",b[dyn[4]:dyn[4]+dyn[5]]))
    active = dict(rows[:next(j for j,x in enumerate(rows) if x[0] == 0)])
    ni,pi = active[1], active[29]
    vi, = struct.unpack_from("<I",b,vs[4]+4)
    v = run(["readelf", "-WV", path], path.parent)
    assert b"File: "+z(pool,vi)+b" " in v and b"PKG_1" in v
    return (pi,ni,vi),(z(pool,pi),z(pool,ni),z(pool,vi)),pool,ps[4]

def package(p, shared, extra=""):
    dirname = "a-long-directory/"+("prefix-libvalue.so" if shared else "prefix-libvalue.sx")
    path = b"$ORIGIN/"+dirname.encode()
    (p/dirname).mkdir(parents=True); (p/"new").mkdir()
    (p/"provider.map").write_text("PKG_1 { global: answer; local: *; };\n")
    for parent,name,value in [(dirname,OLD,17),(dirname,NEW,43),("new",OLD,29)]:
        (p/"provider.c").write_text(f"int answer(void){{return {value};}}\n")
        run(["cc","-fuse-ld=bfd","-fPIC","-shared","-nostdlib","-Wl,--build-id=none,--version-script=provider.map",
             b"-Wl,-soname,"+name,"provider.c","-o",p/parent/name.decode()],p)
    (p/"client.c").write_text(extra+"extern int answer(void); int bound(void){return answer();}\n")
    run(["cc","-fuse-ld=bfd","-fPIC","-shared","-nostdlib","-Wl,--build-id=none,--enable-new-dtags",
         b"-Wl,-rpath,"+path,"client.c","-L"+dirname,b"-l:"+OLD,"-o","source.so"],p)
    return path

def environment():
    env = os.environ.copy()
    for k in ["LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT"]: env.pop(k,None)
    return env

def load(path):
    proc = sp.run([sys.executable,"-c","import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).bound())",path],
                  env=environment(),stdout=sp.PIPE,stderr=sp.PIPE)
    if proc.returncode:
        assert NEW+b": cannot open shared object file" in proc.stderr, proc.stderr
        return None
    return int(proc.stdout)

def test(p,exe,shared,compact):
    before=p/"original"; before.mkdir()
    path = package(before,shared)
    p=p/"installed"; before.rename(p)
    src=p/"source.so"; inds,names,pool,start=inspect(src); pi,ni,vi=inds
    assert names==(path,OLD,OLD) and ni==vi and load(src)==17
    assert (pi+len(path)==ni+len(OLD))==shared
    for arg,args,ans,names1 in [("SET",["--set-rpath",SHORT],29,(SHORT,OLD,OLD)),
                               ("REPLACE",["--replace-needed",OLD,NEW],43,(path,NEW,NEW))]:
        bare=p/"bare.so"; printed=p/"printed.so"
        assert not run([exe,*args,"--output",bare,src],p)
        assert run([exe,"--print-rpath","--print-needed",*args,"--output",printed,src],p)==path+b"\n"+OLD+b"\n"
        assert bare.read_bytes()==printed.read_bytes() and load(bare)==ans
        final,nam,raw,_=inspect(bare)
        assert nam==names1 and run([exe,"--print-rpath","--print-needed",bare],p)==nam[0]+b"\n"+nam[1]+b"\n"
        if compact:
            if arg=="SET": assert final==inds and raw!=pool
            else: assert raw==pool and final==(pi,ni+len(OLD)-len(NEW),vi+len(OLD)-len(NEW))
        provider = p/nam[0].decode().removeprefix("$ORIGIN/")/nam[1].decode()
        withdrawn = provider.with_name("withdrawn")
        provider.rename(withdrawn)
        missing = sp.run([sys.executable,"-c","import ctypes,sys; ctypes.CDLL(sys.argv[1])",bare],
                         env=environment(),stdout=sp.PIPE,stderr=sp.PIPE)
        withdrawn.rename(provider)
        assert missing.returncode and nam[1]+b": cannot open shared object file" in missing.stderr
        print(shared, arg, inds, final, "unchanged pool",raw==pool,ans)
    # A fixed-index candidate at the old dependency. Exactly fillPath bytes for a private slot.
    # On the shared input the independently selected path consumes the original interval too.
    raw=bytearray(src.read_bytes()); text=NEW+b"\0"+b"X"*(len(OLD)-len(NEW)-1)+b"\0"
    raw[start+ni:start+ni+len(OLD)+1]=text
    hyp=p/"fixed.so"; hyp.write_bytes(raw); ids,nam,_,_=inspect(hyp)
    assert ids==inds and nam[1:]==(NEW,NEW)
    expected=path[:-len(OLD)]+NEW if shared else path
    assert nam[0]==expected and load(hyp)==(None if shared else 43)
    print(shared, "fixed-index comparison",ids,nam[0],load(hyp))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editors", nargs="+", type=Path)
    parser.add_argument("--upstream", type=Path)
    a = parser.parse_args()
    for exe,compact in [(exe,True) for exe in a.editors]+([(a.upstream,False)] if a.upstream else []):
        print(exe)
        for shared in [True, False]:
            with tempfile.TemporaryDirectory() as w:
                test(Path(w),exe.resolve(),shared,compact)
