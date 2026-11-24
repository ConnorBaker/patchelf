"""Exercise original index subscribers and the existing cache transition on the flagged edit."""
import argparse
from check import *

def main(cpp,base,lean,d):
    src,providers,at=build(d); original=src.read_bytes()
    cmd=['--replace-needed',OLD,NEW]
    def edit(tool,source,*args,flag=True):
        out=d/'out';out.write_bytes(b'unchanged')
        p=run(tool,*([FLAG] if flag else []),'--print-needed',*args,'--output',out,source)
        assert p.stdout==run(tool,'--print-needed',source).stdout
        b=out.read_bytes()
        if p.returncode:assert b==b'unchanged'
        else:out.chmod(0o755)
        return p.returncode,p.stderr.decode().strip(),b
    for name,b,pairs in inputs(original):
        if name not in ('suffix','resident'):continue
        src.write_bytes(b);args=sum((['--replace-needed',a,v] for a,v in pairs),[])
        assert edit(base,src,*args)[:2]==(1,'patchelf: unsupported changed operation with --no-clobber-old-sections')
        rc,err,ordinary=edit(lean,src,*args,flag=False);assert rc==0
        rc,err,flagged=edit(lean,src,*args);assert rc==0
        def indices(raw):return ([i for n,i in observe(raw)[0] if n==pairs[0][1]],
                                 [i for n,i,_ in observe(raw)[1] if n==pairs[0][1]])
        assert indices(ordinary)!=indices(flagged)
        print('ordinary vs flagged',name,indices(ordinary),indices(flagged))
    src.write_bytes(original)
    sm=parse(original);sym=sm['.symtab'];stab=section(original,list(sm.values())[sym[6]])
    marker,=[i for i in range(sym[4],sym[4]+sym[5],sym[9]) if stab[struct.unpack_from('<I',original,i)[0]:].split(b'\0',1)[0]==b'completed.0']
    v=sm['.gnu.version_r'];idx=list(sm).index('.gnu.version_r')
    for delta in (0,-4):
        b=bytearray(original);struct.pack_into('<HQQ',b,marker+6,idx,v[3]+at-v[4]+delta,4);src.write_bytes(b)
        assert ok(src).endswith('provider 17\n')
        rc,err,raw=edit(lean,src,*cmd)
        assert rc==(delta==0)
        if rc:assert 'name assignment changes observed storage' in err
        else:assert ok(d/'out').endswith('provider 29\n')
        assert edit(cpp,src,*cmd)[0]==0
        print('registered version field or neighbor',delta,rc,err)
    note='.note.nixos.ldcache'
    for suffix,b,pairs in [('versioned',original,cmd),('only-needed',next(b for k,b,_ in inputs(original) if k=='suffix-then-append'),['--replace-needed',OTHER,'value'])]:
        src.write_bytes(b)
        shutil.copyfile(providers/OTHER,providers/'value')
        for tool in (cpp,lean):
            cached=d/'cached';ok(tool,'--build-resolution-cache','--output',cached,src)
            old=cached.read_bytes();before=section(old,parse(old)[note])
            rc,err,out=edit(tool,cached,*pairs);assert rc==0,(tool,err)
            present=note in parse(out)
            assert present==(suffix=='only-needed')
            if present:assert section(out,parse(out)[note])==before
            assert ok(d/'out').endswith('provider '+('29' if suffix=='versioned' else '17')+'\n')
            print('cache',suffix,'C++' if tool==cpp else 'Lean', 'retained' if present else 'dropped')
    # Give the version section a second independent copy of the original pool.
    # GNU runtime version lookup still uses the DT_STRTAB elected from memory.
    old=bytearray(original);sh=struct.unpack_from('<Q',old,40)[0];stride=struct.unpack_from('<H',old,58)[0]
    strings=section(old,sm['.dynstr']);owners=list(sm)
    foreign=owners.index('.comment');v=owners.index('.gnu.version_r')
    struct.pack_into('<I',old,sh+foreign*stride+4,3)
    struct.pack_into('<QQ',old,sh+foreign*stride+24,len(old),len(strings))
    struct.pack_into('<I',old,sh+v*stride+40,foreign);src.write_bytes(old+strings)
    assert ok(src).endswith('provider 17\n')
    rc,err,data=edit(cpp,src,*cmd);assert rc==0
    rows=parse(data);idx=struct.unpack_from('<I',data,at)[0]
    assert idx==rows['.dynstr'][5] and section(data,rows['.comment'])[idx:]==NEW.encode()+b'\0'
    proc=run(d/'out');assert proc.returncode==0 and proc.stdout.endswith(b'provider 29\n') and b'no version information available' in proc.stderr
    assert edit(lean,src,*cmd)[:2]==(1,'patchelf: version or dynamic symbol owners differ')
    print('separate original pool', len(strings), 'C++ vn_file/DT_STRSZ',idx,rows['.dynstr'][5],'glibc warned; Lean refused before publication')
    src.write_bytes(original)
    for tool in (cpp,lean):
        rc,err,b=edit(tool,src,'--set-rpath','$ORIGIN/providers:.',*cmd)
        assert rc==0 and ok(d/'out').endswith('provider 29\n')
        print('preceding changed SET','C++' if tool==cpp else 'Lean','provider 29')
    for tool in (cpp,lean):
        donor=d/'composition';donor.mkdir()
        origin,libs,word=build(donor,soname=True)
        source=origin.read_bytes();stage=donor/'stage';stage.mkdir()
        (stage/'lib').mkdir();shutil.copyfile(libs/NEW,stage/'lib'/NEW)
        out=stage/'guest'
        options=[FLAG,'--set-soname','after-name.so','--set-rpath','$ORIGIN/lib',*cmd,'--output',out,origin]
        assert ok(tool,*options)==''
        emitted=out.read_bytes()
        oldnames=ok(tool,'--print-needed',origin)
        assert ok(tool,'--print-soname','--print-rpath','--print-needed',*options)=='before-name.so\n$ORIGIN/providers\n'+oldnames
        assert out.read_bytes()==emitted and ok(tool,'--print-soname','--print-rpath',out)=='after-name.so\n$ORIGIN/lib\n'
        assert section(emitted,parse(source)['.dynstr'])==section(source,parse(source)['.dynstr'])
        out.chmod(0o755);moved=stage.rename(donor/'moved')
        assert ok(moved/'guest').endswith('provider 29\n')
        (moved/'lib'/NEW).unlink();assert run(moved/'guest').returncode==127
        print('SONAME + RUNPATH + versioned REPLACE','C++' if tool==cpp else 'Lean','original pool intact, moved 29, withdrawn 127')
        shutil.rmtree(donor)

if __name__=='__main__':
    with TemporaryDirectory() as t:main(*(Path(s).resolve() for s in sys.argv[1:]),Path(t))
