"""Compare raw traces and run the generated GNU/Linux package."""
from pathlib import Path
import os, struct, subprocess, sys, tempfile
sys.path.insert(0,str(Path(__file__).resolve().parents[5]/'editor/tests'))
from resolution_note import MAIN
from comparison import dynamic


def fixture(w):
    live=w/'permit/live'; wrong=w/'permit'/os.fsdecode(b'wrong-\xff')
    for p in (w/'blocked',live,wrong,w/'permit/empty'): p.mkdir(parents=True)
    path=b':'.join(map(os.fsencode,(w/'blocked',wrong,live,w/'permit/empty','$ORIGIN/private')))
    for name,symbol,val in [('zguest','package_version',73),('aguest','other',7)]:
        p=live/f'lib{name}.so'
        subprocess.run(['cc','-nostdlib','-shared','-fPIC','-x','c','-',f'-Wl,-soname,{p.name}','-o',p],
                       input=f'int {symbol}(void){{return {val};}}'.encode(),check=True)
        if name=='zguest':
            b=bytearray(p.read_bytes());b[18]^=1;(wrong/p.name).write_bytes(b)
    for name,flags in [('client',[]),('exec',['-no-pie'])]:
        subprocess.run(['cc',*flags,'-Wl,--hash-style=both',b'-Wl,-rpath,'+path,'-x','c','-','-x','none',
                        '-L'+str(live),'-Wl,--no-as-needed','-lzguest','-laguest','-o',w/name],input=MAIN.encode(),check=True)
    empty=bytearray((live/'libzguest.so').read_bytes())
    struct.pack_into('<Q',empty,dynamic(empty)[1][14][0],0)
    (w/'blank-soname').write_bytes(empty)
    subprocess.run(['objcopy','--only-keep-debug',w/'client',w/'split.debug'],check=True)
    return live,wrong,path


def check(cpp,old,lean,w):
    env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','PATCHELF_DEBUG')}
    live,wrong,path=fixture(w)
    def run(tool,*args,e=env): return subprocess.run([tool,*args],cwd=w,env=e,capture_output=True)
    original=(w/'client').read_bytes(); assert run(w/'client').stdout==b'provider 73\n'
    out=w/'out'
    def trial(tool,args,flags,ctx):
        out.write_bytes(b'sentinel');r=run(tool,*flags,*args,e=ctx)
        return r.returncode,r.stdout,r.stderr,out.read_bytes()
    def modes(tool,args):
        quiet=trial(tool,args,[],env);got=trial(tool,args,['--debug'],env)
        for v in ('','0'): assert trial(tool,args,[],env|{'PATCHELF_DEBUG':v})==got
        assert got[:2]==quiet[:2] and got[3]==quiet[3] and (w/'client').read_bytes()==original
        if tool==lean: assert quiet==trial(old,args,[],env)
        return got
    combined=['--print-rpath','--allowed-rpath-prefixes',str(w/'permit'),'--shrink-rpath',
              '--build-resolution-cache','--output','out','client']
    ref,got=(modes(tool,combined) for tool in (cpp,lean))
    assert ref[0]==got[0]==0 and ref[1]==got[1]==path+b'\n'
    new=os.fsencode(live)+b':$ORIGIN/private'
    def image(data):
        out.write_bytes(data);out.chmod(0o751)
        assert run(lean,'--print-rpath','out').stdout==new+b'\n'
        lines=run(out).stdout.splitlines();assert len(lines)==2 and lines[1]==b'provider 73'
        return bytes.fromhex(lines[0][6:].decode('ascii'))
    desc=image(got[3]);assert desc==image(ref[3])
    pairs=desc[:-1].split(b'\0')[:-1]
    resolved=[b'resolved '+n+b' to '+v for n,v in zip(pairs[::2],pairs[1::2])]
    events=[b"removing directory '"+os.fsencode(w/'blocked')+b"' from RPATH because of non-allowed prefix",
            b"ignoring library '"+os.fsencode(wrong/'libzguest.so')+b"' because its machine type differs",
            b"removing directory '"+os.fsencode(wrong)+b"' from RPATH",
            b"removing directory '"+os.fsencode(w/'permit/empty')+b"' from RPATH",
            b"new rpath is '"+new+b"'",*resolved,b'writing out']
    assert got[2].splitlines()==events and [e for e in ref[2].splitlines() if e in events]==events
    assert ref[2]!=got[2]
    for tool in (cpp,lean):
        merged=subprocess.run([tool,'--debug',*combined],cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert merged.returncode==0 and [e for e in merged.stdout.splitlines() if e in [*events,path]]==[*events,path]
    print('combined stderr lines',len(ref[2].splitlines()),len(events),'resolved',len(resolved))
    # Optional stderr events may fail before reading and between publications.
    with open('/dev/full','wb',buffering=0) as full:
        for tool in (cpp,old,lean):
            variants=[([],env)] if tool==old else [([],env),(['--debug'],env),([],env|{'PATCHELF_DEBUG':''})]
            for flag,e in variants:
                (w/'a').write_bytes(original);(w/'b').write_bytes(original)
                cmd=[tool,*flag,'--set-os-abi','FreeBSD','a','b','missing']
                r=subprocess.run(cmd,cwd=w,env=e,stdout=subprocess.PIPE,stderr=full)
                assert r.returncode!=0 and all((w/n).read_bytes()[7]==9 for n in ('a','b'))
                out.write_bytes(b'sentinel')
                r=subprocess.run([tool,*flag,*combined],cwd=w,env=e,stdout=subprocess.PIPE,stderr=full)
                assert r.returncode==0 and r.stdout==path+b'\n' and image(out.read_bytes())==desc
                r=subprocess.run([tool,*flag,'--print-rpath','--set-os-abi','FreeBSD','--output','.','client'],
                                 cwd=w,env=e,stdout=subprocess.PIPE,stderr=full)
                assert r.returncode!=0 and r.stdout==path+b'\n'
                r=subprocess.run([tool,*flag,'--print-rpath',*(['client']*128)],cwd=w,env=e,
                                 stdout=full,stderr=subprocess.PIPE)
                assert (r.returncode==0)==(tool==cpp)
    (w/'cached').write_bytes(got[3])
    for args in (['--print-interpreter','client'],['--print-os-abi','client'],['--print-rpath','client'],
                 ['--print-soname','blank-soname'],['--shrink-rpath',str(live/'libzguest.so')],
                 ['--print-rpath','--shrink-rpath','split.debug'],['--print-needed','client'],['--print-soname','exec'],['--print-soname','client'],
                 ['--print-soname',str(live/'libzguest.so')],['--print-execstack','client'],
                 ['--print-rpath','--build-resolution-cache',str(live/'libzguest.so')],
                 ['--build-resolution-cache','--output','out','cached']):
        assert modes(cpp,args)==modes(lean,args),args
    # Holding e_machine fixed isolates the editors' existing EI_CLASS disagreement.
    neighbor=wrong/'libzguest.so'; original_header=neighbor.read_bytes()
    header=bytearray((live/'libzguest.so').read_bytes());header[4]=1;neighbor.write_bytes(header)
    args=combined[:4]+['--output','out','client']
    ref,got=(modes(tool,args) for tool in (cpp,lean))
    rejected=b"removing directory '"+os.fsencode(wrong)+b"' from RPATH"
    assert ref[0]==got[0]==0 and rejected not in ref[2].splitlines() and rejected in got[2].splitlines()
    assert b'because its machine type differs' not in got[2]
    neighbor.write_bytes(original_header)
    for args in (['--print-rpath','missing'],['--build-resolution-cache','--output','out','cached']):
        if args[-1]=='cached': (live/'libaguest.so').unlink()
        ref,got=(modes(tool,args) for tool in (cpp,lean))
        assert ref[0]==got[0]==1 and ref[3]==got[3]==b'sentinel'
        assert ref[2].splitlines()[:-1]==got[2].splitlines()[:-1] and b'writing out' not in got[2]
    print('queries, missing source, stale note, exact repeat and quiet/flag/environment controls passed')


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp: check(*(str(Path(p).resolve()) for p in sys.argv[1:]),Path(tmp))
