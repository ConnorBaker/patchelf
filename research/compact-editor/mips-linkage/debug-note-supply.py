"""Compare original-address and elected-section readings of the same GNU ABI tag."""
import argparse
import gzip
import runpy
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE, run

rows = runpy.run_path(str(HERE/'debug-rows.py'))
directory, programs, dynamic, monitor, notes, word, half = (
    rows[k] for k in ('directory','programs','dynamic','monitor','notes','word','HALF'))
CELL, WATCH, DEBUG = (rows[k] for k in ('CELL','WATCH','DEBUG'))


def check(a,w):
    packet = HERE.parents[1]/'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    def save(name,data):
        p = w/name
        p.write_bytes(data)
        p.chmod(0o755)
        return p
    def original(name):
        return bytearray(gzip.decompress((packet/(name+'.gz')).read_bytes()))
    main = original('source')
    pos,_,active,_ = dynamic(main)
    i, = [i for i,row in enumerate(active) if row[0]==DEBUG]
    main[pos+8*i:pos+8*len(active)] = main[pos+8*(i+1):pos+8*(len(active)+1)]
    rx = programs(main,1)[0]
    site = word(main,rx+8)+word(main,rx+16)
    def watched(addr):
        data = monitor(main,addr,enroll=True)
        symtab, = [s for s in directory(data,False) if word(data,s+4)==2]
        half.pack_into(data,word(data,symtab+16)+45*16+14,0xfff1)
        return data
    cases = [
        ('fixed',main,0,'fixed',False),('loose',main,0,'lookup',True),
        ('first',watched(site),0,'lookup',False),('second',watched(site+1),0,'lookup',True),
        ('later',watched(site),word(main,rx+4)+word(main,rx+16)+1,'lookup',True),
        ('watch',monitor(main,WATCH,enroll=True),0,'lookup',True)]
    cases += [(n,original(n),0,'fixed',True) for n in ('libfoo','libbar')]
    args = []
    for n,src,minimum,profile,_ in cases:
        args += [save(n+'.in',src),w/n,str(minimum),profile]
    subprocess.run(['lake','env','lean','--run',HERE/'DebugNoteSupply.lean',*args],
                   cwd=HERE.parents[2]/'theory',check=True)
    for n,src,_,_,accepted in cases:
        f = w/n
        assert f.exists()==accepted
        if not accepted:
            continue
        out = f.read_bytes()
        old,base,tape,tail = dynamic(src)
        assert dynamic(out) == (old-8,base-8,[(DEBUG,0)]+tape,tail)
        assert len(out)==len(src) and notes(out)==notes(src)
        assert run('readelf','-nW',w/(n+'.in'))[0]==run('readelf','-nW',f)[0]
        for s in (r for r in directory(src,False) if word(src,r+4)==7):
            i,j,k = word(src,s+16),word(out,s+16),word(src,s+20)
            assert src[i:i+k]==out[j:j+k]
        regions = sorted((word(out,s+16),word(out,s+20)) for s in directory(out,False)
                         if word(out,s+4)!=8 and word(out,s+20)>0)
        assert all(p+l<=q for (p,l),(q,_) in zip(regions,regions[1:]))
        symbols = run('readelf','-sW',f)[0].splitlines()
        dyn, = [s for s in symbols if s.split()[-1:]==[b'_DYNAMIC']]
        assert int(dyn.split()[1],16)==base-8
        if n not in ('libfoo','libbar'):
            abi, = [s for s in symbols if s.split()[-1:]==[b'__abi_tag']]
            assert int(abi.split()[1],16)==word(out,directory(out,False)[int(abi.split()[6])]+12)
    lib = w/'lib'
    lib.mkdir()
    def guest(data,answer):
        f = save('guest',data)
        for mode in ([],['-E','LD_BIND_NOW=1']):
            run(a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(lib),*mode,f,rc=answer)
    for n in ('libfoo','libbar'):
        (lib/(n+'.so')).symlink_to(w/(n+'.in'))
    guest(main,46)
    guest(monitor(main,CELL,pointer=True),1)
    for n in ('libfoo','libbar'):
        link = lib/(n+'.so')
        link.unlink()
        link.symlink_to(w/n)
    loose = (w/'loose').read_bytes()
    for data,abi_value,note_value in ((main,2,0),(loose,21,4)):
        guest(data,46)
        guest(monitor(data,0x400214),abi_value)
        guest(monitor(data,0x400215),0)
        guest(monitor(data,site),note_value)
        guest(monitor(data,site+1),0)
        guest(monitor(data,WATCH),124)
        guest(monitor(data,CELL,pointer=True),1)
    for n,answer in [('watch',124),('second',0),('later',0)]:
        guest((w/n).read_bytes(),answer)
    for tool,oldbyte in ((a.selected,None),(a.broader,124),(a.upstream,5)):
        target = save('renamed',b'keep')
        run(tool,'--replace-needed','libfoo.so','libmoo.so','--output',target,w/'loose',rc=int(oldbyte is None))
        data = target.read_bytes()
        if oldbyte is None:
            assert data==b'keep'
            continue
        assert notes(data)==notes(main)
        assert run(tool,'--print-needed',target)[0]==b'libmoo.so\nlibc.so.6\n'
        guest(data,127)
        alias = lib/'libmoo.so'
        alias.symlink_to('libfoo.so')
        guest(data,46)
        guest(monitor(data,CELL,pointer=True),1)
        guest(monitor(data,WATCH),oldbyte)
        alias.unlink()
    print('Original fixed ABI byte 2→21, retained NOTE contents, mapped tail 0→4/0→0 and continuation verified.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for opt in ('selected','broader','upstream','qemu','sysroot'):
        parser.add_argument('--'+opt,type=lambda p:Path(p).resolve(),required=True)
    with TemporaryDirectory(prefix='mips-note-supply-') as d:
        check(parser.parse_args(),Path(d))
