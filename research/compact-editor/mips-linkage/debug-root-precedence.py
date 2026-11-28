"""Read the MIPS debugger cell selected by Ubuntu glibc 2.39.

On the archived executable, change only the relative displacement by +4.
The original relative row then names 0x420014 while DT_MIPS_RLD_MAP and the
.rld_map section still name 0x420010. Inspect both addresses in a live
process before DEBUG, after a successful edit, and after a dependency rename.
An independently realized tail shows that an edit can retain the relative
destination. Pinned upstream (2b4b49d36) rebinds it to the named section.
Run with --help for the four required paths. The release decides admission.
"""
import argparse
import gzip
import runpy
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE, run

rows = runpy.run_path(str(HERE/'debug-rows.py'))
dynamic, monitor, backing, notes = (rows[k] for k in ('dynamic','monitor','backing','notes'))
WORD, PAIR, REL, DEBUG, MAIN, CELL = (rows[k] for k in ('WORD','PAIR','REL','DEBUG','MAIN','CELL'))


def check(a,w):
    package = HERE.parents[1]/'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    lib = w/'lib'
    lib.mkdir()
    def save(name,data):
        f = w/name
        f.write_bytes(data)
        f.chmod(0o755)
        return f
    for n in ('libfoo','libbar'):
        (lib/(n+'.so')).write_bytes(gzip.decompress((package/(n+'.gz')).read_bytes()))
    def guest(data,result):
        for mode in ([],['-E','LD_BIND_NOW=1']):
            run(a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(lib),*mode,save('guest',data),rc=result)
    def present(data,addr):
        code = monitor(data,addr,pointer=True)
        # After loading the pointer return whether it is non-null.
        WORD.pack_into(code,backing(code,MAIN,4096)+12,0x0008102b)  # sltu v0,zero,t0
        return code
    def readings(data,root):
        guest(data,46)
        for addr in (CELL,CELL+4):
            guest(present(data,addr),int(root==addr))
        if root is not None:
            guest(monitor(data,root,pointer=True),1)
    def edit(tool,data,args,required=True):
        out = save('output',b'keep')
        process = subprocess.run([tool,*args,'--output',out,save('input',data)],capture_output=True,timeout=30)
        if process.returncode:
            assert not required and process.returncode==1 and out.read_bytes()==b'keep',process.stderr
            return None
        result = out.read_bytes()
        if args==['--add-debug-tag']:
            _,old_base,old,old_stop = dynamic(data)
            _,new_base,fresh,new_stop = dynamic(result)
            assert [t for t,_ in fresh]==[DEBUG]+[t for t,_ in old] and fresh[0]==(DEBUG,0)
            if tool==a.candidate:
                expected = [(t,(v+old_base-new_base-8)%2**32 if t==REL else v) for t,v in old]
                assert fresh[1:]==expected and old_stop[0]==new_stop[0] and notes(result)==notes(data)
        else:
            assert run(tool,'--print-needed',out)[0]==b'libmoo.so\nlibc.so.6\n'
        return result
    source = bytearray(gzip.decompress((package/'source.gz').read_bytes()))
    pos,base,old,_ = dynamic(source)
    i, = [i for i,(tag,_) in enumerate(old) if tag==DEBUG]
    source[pos+8*i:pos+8*len(old)] = source[pos+8*(i+1):pos+8*(len(old)+1)]
    _,_,rows,_ = dynamic(source)
    rel, = [i for i,(tag,_) in enumerate(rows) if tag==REL]
    absolute, = [i for i,(tag,_) in enumerate(rows) if tag==0x70000016]
    assert base+8*rel+rows[rel][1]==rows[absolute][1]==CELL
    add = ['--add-debug-tag']
    initial = edit(a.candidate,source,add)
    readings(initial,CELL)
    for drop_abs,drop_rel in ((True,False),(False,True),(True,True)):
        sample = source.copy()
        if drop_abs:
            PAIR.pack_into(sample,pos+8*absolute,30,0)          # DT_FLAGS=0
        if drop_rel:
            PAIR.pack_into(sample,pos+8*rel,0x6ffffffb,0)     # DT_FLAGS_1=0
        root = None if drop_abs and drop_rel else CELL
        readings(sample,root)
        changed = edit(a.candidate,sample,add,False)
        if changed is not None:
            readings(changed,root)
        print(f'absolute={not drop_abs} relative={not drop_rel} published={changed is not None}')
        readings(edit(a.upstream,sample,add),root)
    mixed = source.copy()
    WORD.pack_into(mixed,pos+8*rel+4,rows[rel][1]+4)
    readings(mixed,CELL+4)
    edited_mixed = edit(a.candidate,mixed,add,False)
    if edited_mixed is not None:
        readings(edited_mixed,CELL+4)
    print(f'differing roots published={edited_mixed is not None}')
    readings(edit(a.upstream,mixed,add),CELL)
    # On the same allocation as an accepted input, derive both old- and
    # elected-table values directly from mixed's originally elected destination.
    alternative = bytearray(initial)
    new_pos,new_base,after,_ = dynamic(initial)
    assert [tag for tag,_ in after]==[DEBUG]+[tag for tag,_ in rows] and new_pos!=pos
    WORD.pack_into(alternative,pos+8*rel+4,rows[rel][1]+4)
    WORD.pack_into(alternative,new_pos+8*(rel+1)+4,(CELL+4-new_base-8*(rel+1))%2**32)
    assert notes(alternative)==notes(mixed) and dynamic(alternative)[2][rel+1][0]==REL
    readings(alternative,CELL+4)
    ignored = source.copy()
    WORD.pack_into(ignored,pos+8*absolute+4,new_base)
    readings(ignored,CELL)
    ignored_output = edit(a.candidate,ignored,add,False)
    print(f'absolute root in RX tail published={ignored_output is not None}')
    if ignored_output is not None:
        readings(ignored_output,CELL)
    related = bytearray(initial)
    WORD.pack_into(related,pos+8*absolute+4,new_base)
    WORD.pack_into(related,new_pos+8*(absolute+1)+4,new_base)
    readings(related,CELL)
    guest(monitor(ignored,new_base),0)
    guest(monitor(related,new_base),21)
    rename = ['--replace-needed','libfoo.so','libmoo.so']
    next_file = edit(a.candidate,alternative if edited_mixed is None else edited_mixed,rename,False)
    renamed = edit(a.upstream,alternative,rename)
    guest(renamed,127)
    if next_file is not None:
        guest(next_file,127)
    (lib/'libmoo.so').symlink_to('libfoo.so')
    if next_file is not None:
        readings(next_file,CELL+4)
    print(f'differing roots rename published={next_file is not None}')
    readings(renamed,CELL)
    print('Relative-only, absolute-only, absent and conflicting MIPS debugger roots and continuation verified.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('candidate','upstream','qemu','sysroot'):
        parser.add_argument('--'+arg,type=lambda x:Path(x).resolve(),required=True)
    with TemporaryDirectory(prefix='mips-debug-roots-') as d:
        check(parser.parse_args(),Path(d))
