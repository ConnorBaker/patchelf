"""Compare the two ordinary command binaries on the same versioned package inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
from tempfile import TemporaryDirectory
from time import monotonic_ns

HERE=Path(__file__).resolve().parent
RES=HERE.parents[2]
SHA=['3b88e2d4d750dac8c4bb24f6810df434bd0874af78bf12c988676ceebfa7a1b0',
     'ac41ee1e54923b4dd23e1195b546c05592b40045d24bb8d56bf9d3d95d00ed5b']
digest=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()

def sections(data):
    assert data[:6]==b'\x7fELF\x02\x01'
    start,=struct.unpack_from('<Q',data,40);size,count=struct.unpack_from('<HH',data,58)
    return [struct.unpack_from('<II4QII2Q',data,start+j*size) for j in range(count)]

def inventory(src):
    data=src.read_bytes(); out={}
    for sh in sections(data):
        if sh[1]==11:out['dynamic-symbols']=sh[5]//sh[9]
        if sh[1] not in (0x6ffffffd,0x6ffffffe):continue
        definition=sh[1]==0x6ffffffd
        pos=sh[4]; count=sh[7]; aux=0
        for _ in range(count):
            aux+=struct.unpack_from('<H',data,pos+(6 if definition else 2))[0]
            pos+=struct.unpack_from('<I',data,pos+(16 if definition else 12))[0]
        out['definition' if definition else 'need']=[count,aux]
    return out

def generate(d,n,parents=1):
    version=d/'many.map'; file=d/f'versions-{n}-{parents}.so'
    version.write_text('V0 {global: answer; local: *;};\n'+''.join(f'V{i} {{}} ' + ' '.join(f'V{j}' for j in range(max(0,i-parents),i))+';\n' for i in range(1,n)))
    sp.run(['cc','-shared','-nostdlib','-fPIC','-Wl,-soname,libmany.so,--hash-style=both,--version-script='+str(version),
            '-x','c','-','-o',file],input=b'int answer(void){return 29;}',check=True)
    return file

def measure(exes,d,src,args,old_text,check,rounds):
    dest=src.parent/'result.so' if src.parent==d/'paired' else d/'result.so'
    # The GNU provider path is $ORIGIN-relative. Keep those edited libraries next to the providers.
    if src.stem in ('bfd','gold'):dest=src.parent/'replacement.so'
    original=digest(src); expected=None; rows=[]
    src.read_bytes()
    for j in range(rounds):
        order=[0,1] if j%2==0 else [1,0]
        for k in order:
            dest.write_bytes(b'old output')
            start=monotonic_ns()
            p=sp.run(['/usr/bin/time','-f','%M','-o',d/'rss',exes[k],*args,'--output',dest,src],capture_output=True)
            ms=(monotonic_ns()-start)/1e6
            rss=int((d/'rss').read_text())
            assert p.returncode==0 and p.stdout==old_text and not p.stderr,(p.returncode,p.stdout,p.stderr)
            out=digest(dest)
            assert out!=original
            if expected is None:expected=out
            assert out==expected,(src,exes[k])
            rows.append([k,round(ms,2),rss])
        if j==0:check(dest)
    assert original==digest(src)
    return dict(source=str(src),source_sha=original,bytes=src.stat().st_size,versions=inventory(src),
        output_sha=expected,args=args,stdout=old_text.decode().strip(),runs=rows)

def failures(d,exes):
    x=runpy.run_path(str(RES/'version-sites/observations.py')); pair=d/'paired'
    _,sh=x['two_records'](pair)
    good=(pair/'good.so').read_bytes();first=sh[4]
    second=first+struct.unpack_from('<I',good,first+12)[0]
    aux=first+struct.unpack_from('<I',good,first+8)[0]
    out={}
    for name,idx,revision in [('bad-index',True,False),('bad-link',False,True),('both',True,True)]:
        t=bytearray(good)
        if idx:struct.pack_into('<I',t,aux+8,0xffffffff)
        if revision:struct.pack_into('<H',t,second,2)
        src=pair/(name+'.so');src.write_bytes(t); vals=[]
        for exe in exes:
            assert sp.check_output([exe,'--print-needed',src])==b'libx.so\nliby.so\n'
            dest=pair/'failure.so';dest.write_bytes(b'prior')
            p=sp.run([exe,'--print-needed','--replace-needed','libx.so','liby.so','--output',dest,src],capture_output=True)
            assert p.returncode==1 and p.stdout==b'libx.so\nliby.so\n' and dest.read_bytes()==b'prior'
            vals.append(p.stderr.decode().strip())
        assert vals[0]==vals[1]
        out[name]=vals[0]
    assert out['both']==out['bad-link'] and out['bad-index']!=out['bad-link']
    source=generate(d,8)
    data=bytearray(source.read_bytes()); owner,=[s for s in sections(data) if s[1]==0x6ffffffd]
    pos=owner[4]
    for _ in range(owner[7]-1):pos+=struct.unpack_from('<I',data,pos+16)[0]
    struct.pack_into('<H',data,pos,2);source.write_bytes(data)
    for exe in exes:
        dest=pair/'soname.so'
        assert sp.check_output([exe,'--print-soname',source])==b'libmany.so\n'
        sp.run([exe,'--set-soname','libmany.so','--output',dest,source],check=True)
        assert dest.read_bytes()==data
        dest.write_bytes(b'prior')
        cp=sp.run([exe,'--print-soname','--set-soname','ibmany.so','--output',dest,source],capture_output=True)
        assert cp.returncode==1 and cp.stdout==b'libmany.so\n' and cp.stderr.decode().strip()==out['bad-link']
        assert dest.read_bytes()==b'prior'
    out['existing-soname']='print succeeds; identical SET copies original; changed SET prints then refuses'
    return out

def two_goals(d,exes):
    b=runpy.run_path(str(RES.parent/'compare.py'));p=d/'two-goals';p.mkdir()
    path=b['package'](p,True);old=b['OLD'];new=b['NEW'];short=b['SHORT']
    src=p/'source.so';assert b['load'](src)==17
    (p/'provider.c').write_text('int answer(void){return 73;}')
    sp.run(['cc','-fuse-ld=bfd','-shared','-nostdlib','-fPIC','-Wl,--build-id=none,--version-script=provider.map,-soname,libvalue.so',
            'provider.c','-o','new/libvalue.so'],cwd=p,check=True)
    setpath=['--set-rpath',short];replace=['--replace-needed',old,new]
    outcomes={}
    for label,args,want,names in [('SET',setpath,29,(short,old,old)),('REPLACE',replace,43,(path,new,new)),
                                  ('combined',setpath+replace,73,(short,new,new))]:
        result=set()
        for exe in exes:
            for flags in ([],['--print-rpath','--print-needed']):
                out=p/'edited.so'
                assert sp.check_output([exe,*flags,*args,'--output',out,src])==(path+b'\n'+old+b'\n' if flags else b'')
                result.add(digest(out));assert b['inspect'](out)[1]==names and b['load'](out)==want
        assert len(result)==1
        outcomes[label]=dict(output=result.pop(),provider=want)
    (p/'new/libvalue.so').unlink()
    assert b['load'](out) is None
    return outcomes

def main(args,d):
    exes=[args.baseline.resolve(),args.staged.resolve()]
    expected=SHA.copy()
    if args.control:expected[0]='95006ff43a7c9601dd523c90068086824198561a02f4f4a58a73c6a66cd0ffdc'
    assert list(map(digest,exes))==expected
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    cli=d/'probe'; sp.run(['cc','-o',cli,HERE/'probe.c','-ldl'],check=True)
    rows={}
    def soname(tag,src,name,call,want):
        src=src.resolve()
        def check(path):
            assert sp.check_output([cli,path,call])==want
        check(src)
        def changed(path):
            check(path)
            assert sp.check_output([exes[1],'--print-soname',path])==name[1:].encode()+b'\n'
        rows[tag]=measure(exes,d,src,['--print-soname','--set-soname',name[1:]],name.encode()+b'\n',changed,args.rounds)
        print(tag, rows[tag]['runs'],flush=True)
    for j,p in enumerate(args.library):
        soname('library-'+str(j),p,'libstdc++.so.6','__cxa_demangle',b'foo()\n')
    for num in args.sizes:
        soname('nodes-'+str(num),generate(d,num),'libmany.so','answer',b'29\n')
    if args.control:
        for degree in args.fanout:
            soname('parents-'+str(degree),generate(d,args.records,degree),'libmany.so','answer',b'29\n')
    pair=d/'gnu';pair.mkdir(); g=runpy.run_path(str(RES/'independent.py'))
    name,src=next(iter(g['prepare'](pair))); assert g['probe'](src).stdout=='31 107\n'
    def replaced(dest):
        assert g['probe'](dest).stdout=='79 107\n'
        assert sp.check_output([exes[1],'--print-needed',dest])==b'otherABI.so\n'
    rows[name]=measure(exes,d,src,['--print-needed','--replace-needed','source-data.so','otherABI.so'],
                       b'source-data.so\n',replaced,args.rounds)
    print('package controls',rows[name]['runs'],flush=True)
    return dict(executables=expected,cpu=os.sched_getaffinity(0).pop(),rounds=args.rounds,
                machine=os.uname().machine,kernel=os.uname().release,cases=rows,errors=failures(d,exes),package=two_goals(d,exes))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ('baseline','staged','output'):ap.add_argument(arg,type=Path)
    ap.add_argument('--library',type=Path,action='append',default=[])
    ap.add_argument('--sizes',type=int,nargs='*',default=[32,256,1024,4096])
    ap.add_argument('--records',type=int,default=192)
    ap.add_argument('--fanout',type=int,nargs='+',default=[1,8,32,96])
    ap.add_argument('--control',action='store_true',help='use the matched interleaved-reading build and fixed-symbol graph series')
    ap.add_argument('--rounds',type=int,default=3)
    a=ap.parse_args(); os.environ.pop('PATCHELF_DEBUG',None)
    with TemporaryDirectory(prefix='elf-version-runtime-') as stage:
        data=main(a,Path(stage))
    a.output.write_text(json.dumps(data,indent=2)+'\n')
