"""Read original and published ELF files and execute each versioned provider choice."""
import os, sys, tempfile, struct
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
old=Path(__file__).resolve().parents[1]/'packages.py'
spec=spec_from_file_location('original',old);c=module_from_spec(spec);spec.loader.exec_module(c)
from comparison import library,sections,run

PATH=b'$ORIGIN/private:/nix/store/123456789abcdfghijklmnpqrsvwxyza-retained'
REQ='123456789abcdfghijklmnpqrsvwxyza'
MARK='0abcdfghijklmnpqrsvwxyz012345678'
def check(w,tools):
    pool=w/'private';pool.mkdir()
    script=w/'symbols';script.write_text('ZLIB_1.2.0.2 { global: zlibCompileFlags; };')
    library(pool/'libz.so.1','unsigned long zlibCompileFlags(void){return 7341;}',
            '-Wl,-soname,libz.so.1,--version-script='+str(script))
    p=w/'guest';run(['cc','-x','c','-','-ldl','-o',p],data='''
#define _GNU_SOURCE
#include <stdio.h>
#include <dlfcn.h>
int main(int argc,char**argv){
  void *h=dlopen(argv[1],RTLD_NOW); if(!h){puts(dlerror());return 1;}
  unsigned long (*a)(void)=dlsym(h,"answer");
  unsigned long *s=dlsym(h,"subscriber");
  Dl_info i;
  const unsigned long *ref=dlsym(h,"ref_0abcdfghijklmnpqrsvwxyz012345678");
  if(!ref || *ref!=93 || !a || !s || !dladdr(dlvsym(h,"zlibCompileFlags","ZLIB_1.2.0.2"),&i))return 2;
  printf("%lu %lu %s\\n",a(),*s,i.dli_fname);return 0;
}''')
    def guest(f):
        result=run([p,f],ok=False)
        if result.returncode:return result.stdout.strip()
        val,sub,name=result.stdout.strip().split(' ',2)
        return int(val),int(sub),name
    def scan(f):
        scanner=os.environ.get("PACKED_SCANNER")
        if not scanner: return
        actual=set(run([scanner,f,MARK+'-original',REQ+'-retained']).stdout.splitlines())
        expected={MARK,REQ} if PATH in f.read_bytes() else {MARK}
        assert actual==expected,(f,actual)
    def call(tool,args,inp,out):
        out.write_bytes(b'sentinel')
        ret=run([tool,*args,'--output',out,inp],ok=False)
        if ret.returncode:assert out.read_bytes()==b'sentinel'
        return ret
    def wins(f):
        d=f.read_bytes();_,_,ss=sections(d)
        a=next(s for s in ss if s[1]==6);return [(s[4],s[5]) for s in (a,ss[a[6]])]
    def verify(f,flags,keep):
        obs=guest(f)
        assert obs==(7341,42,str(pool/'libz.so.1')),obs
        assert run([tool,'--print-rpath',f]).stdout==PATH.decode()+'\n'
        assert run([tool,'--print-soname',f]).stdout==original_soname
        assert 'ZLIB_1.2.0.2' in run(['readelf','-V',f]).stdout
        assert run([tool,'--print-needed',f]).stdout=='libz.so.1\n'
        rows=c.words(f.read_bytes())[0]
        assert len([i for t,i,_ in rows if t==29])==1 and [i for t,i,_ in rows if t==c.FLAGS1]==([c.NODEFLIB] if flags else [])
        assert MARK.encode() in f.read_bytes() and REQ.encode() in f.read_bytes()
        if stored and label=='trial':
            previous=next(i for t,i,_ in c.words(orig)[0] if t==14)
            assert [i for t,i,_ in rows if t==14]==[previous]
            assert [i for t,i,_ in rows if t==29]==[previous+len(b'libexample.so.')]
            assert wins(f)[1]==windows[1]
        scan(f)
        hidden=pool/'hidden';lib=pool/'libz.so.1';lib.rename(hidden)
        try:
            fallback=guest(f)
            if flags: assert isinstance(fallback,str) and 'libz.so.1' in fallback,fallback
            else: assert fallback[0]!=7341 and fallback[1]==42,fallback
        finally: hidden.rename(lib)
        if keep:assert all(f.read_bytes()[a:a+l]==orig[a:a+l] for a,l in windows)
    for n,stored in ((0,False),(1,False),(0,True),(1,True),(5,False)):
        print('original spare option',n,'resident suffix',stored,flush=True)
        inp=w/f'lib-{n}.so'
        library(inp,'extern unsigned long zlibCompileFlags(void); unsigned long answer(void){return zlibCompileFlags();} unsigned long subscriber=42; const unsigned long ref_'+MARK+'=93;',
            *(['-Wl,-soname,libexample.so.'+PATH.decode()] if stored else []), f'-Wl,-z,lazy,--spare-dynamic-tags={n},--no-as-needed','-L'+str(pool),'-l:libz.so.1')
        orig=inp.read_bytes();windows=wins(inp)
        assert guest(inp)[0]!=7341 and guest(inp)[1]==42
        assert 'ZLIB_1.2.0.2' in run(['readelf','-V',inp]).stdout
        a,l=windows[1];assert MARK.encode() in orig[a:a+l]
        assert (PATH in orig[a:a+l])==stored
        begin,size=windows[0]
        physical=list(struct.iter_unpack('<QQ',orig[begin:begin+size]))
        stop=next((i for i,(tag,_) in enumerate(physical) if not tag),None)
        capacity=-1 if stop is None else len(physical)-stop-1
        print('actual spare',capacity)
        scan(inp)
        retained={}
        for label,tool in tools.items():
            original_soname=run([tool,'--print-soname',inp],ok=False).stdout
            for keep in (False,True):
                k=[c.KEEP] if keep else []; st=['--set-rpath',PATH.decode()]
                for op,flags in [('path',st),('both',st+[c.OP]),('reverse',[c.OP]+st)]:
                    out=w/(op+'.so');a=call(tool,k+flags,inp,out)
                    print(n,label,keep,op,a.returncode,a.stderr.strip())
                    assert bool(a.returncode)==(capacity<0 or (capacity==0 and label=='base')),(n,stored,op,a)
                    if a.returncode:continue
                    verify(out,op!='path',keep)
                    if capacity==0 and op=='path':
                        after=wins(out);before=[x for x in windows]
                        print('physical',label,'keep',keep,'stored',stored,
                              'original',len(orig),before,'result',out.stat().st_size,after)
                    if label=='base':retained[keep,op]=out.read_bytes()
                    if label=='trial' and (keep,op) in retained:assert out.read_bytes()==retained[keep,op]
                    if op=='reverse': assert out.read_bytes()==(w/'both.so').read_bytes()
                    show=w/'print.so';r=call(tool,['--print-rpath','--print-needed',*k,*flags],inp,show)
                    assert not r.returncode and r.stdout=='\nlibz.so.1\n' and show.read_bytes()==out.read_bytes(),r
                for order in (([c.OP],st),(st,[c.OP])):
                    mid=w/'mid.so';dst=w/'end.so';one=call(tool,k+order[0],inp,mid)
                    assert bool(one.returncode)==(capacity<0 or (label=='base' and capacity==0 and order[0]==st)),(n,stored,one)
                    if one.returncode:continue
                    two=call(tool,k+order[1],mid,dst)
                    print(n,label,keep,'seq',order[0][0],two.returncode,two.stderr.strip())
                    remaining=wins(mid)[0][1]//16-len(c.words(mid.read_bytes())[0])
                    assert bool(two.returncode)==(label=='base' and order[1]==st and remaining==0),(n,stored,two)
                    if not two.returncode:verify(dst,True,keep)
        if capacity!=0 or stored:continue
        ss=sections(orig)[2];dyn=next(z for z in ss if z[1]==6)
        tag,val,idx=next(r for r in c.words(orig)[0] if r[0]==5)
        for delta in (0,8):
            b=bytearray(orig)
            for sym in (z for z in ss if z[1] in (2,11)):
                names=ss[sym[6]][4]
                loc,=[i for i in range(sym[4],sym[4]+sym[5],sym[9]) if b.startswith(
                        b'subscriber\0',names+struct.unpack_from('<I',b,i)[0])]
                struct.pack_into('<HQQ',b,loc+6,ss.index(dyn),dyn[3]+idx-dyn[4]+delta,8)
            attached=w/'observed.so';attached.write_bytes(b);prev=guest(attached)
            assert (prev[1]!=val if delta else prev[1]==tag),prev
            for keep in (False,True):
                for flags in ([],[c.OP]):
                    args=([c.KEEP] if keep else [])+['--set-rpath',PATH.decode()]+flags
                    out=w/'observed-result.so';ret=call(tools['trial'],args,attached,out)
                    if delta:
                        assert ret.returncode and 'retained reader observes changed startup value' in ret.stderr,ret
                    else:
                        assert ret.returncode and 'changed initialized DYNAMIC object' in ret.stderr,ret
                    print('subscriber',delta,'keep',keep,'flags',bool(flags),ret.returncode,ret.stderr.strip())
if __name__=='__main__':
    assert len(sys.argv)==4,'PREVIOUS_EDITOR CANDIDATE_EDITOR UPSTREAM'
    with tempfile.TemporaryDirectory() as d:
        check(Path(d),dict(zip(['base','trial','upstream'],map(Path,sys.argv[1:]))))
