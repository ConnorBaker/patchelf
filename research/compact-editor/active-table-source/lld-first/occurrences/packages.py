"""Compare physical sharing and logical parent occurrences on the two complete commands."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'version-count'))
from cases import DEF, SHARED, table
from parents import VERS, names
native_sha = 'd160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff'
sha = lambda data: hashlib.sha256(data).hexdigest()


def hierarchy(w,native,expected,new):
    # Reuse the original checks on complete outputs and programs, updating the expected
    # native identity and one success bit for the new reader. Pin the entire fixture.
    source = here.parent/'version-law/shared-suffix.py'
    text = source.read_text()
    assert sha(text.encode()) == 'da43bc93cc3cfe9030d48d9a839e70569736d35528a0b4e16be7e408f51dce9d'
    if new:
        assert text.count("('shared',used,False)")==1
        text=text.replace("('shared',used,False)", "('shared',used,True)")
    ns={'__file__':str(source),'__name__':'occurrence_fixture'}
    exec(compile(text,str(source),'exec'),ns)
    ns['SHARED']=expected
    execute=ns['run']
    trials={}
    def record(*args,**kwargs):
        process=execute(*args,**kwargs)
        if '--set-rpath' in args:
            body=args[-1].read_bytes()
            size=table(body,DEF)[1]
            case=trials.setdefault(str(size),{})
            case['source']=sha(body)
            if process.returncode == 0:
                final=names(args[-2])
                parents=[row[1:] for row in final[-5:]]
                suffixes={tuple(a for a,_ in row) for row in parents}
                assert len(suffixes)==(5 if size==440 else 1)
                listing=execute('readelf','-VW',args[-2],cwd=w).stdout.decode()
                for i,(_,name) in enumerate(parents[0],start=1):
                    assert listing.count(f'Parent {i}: {name}\n')==5
            case['print' if '--print-rpath' in args else 'bare']={
                'status':process.returncode,'stdout':process.stdout.decode(),'stderr':process.stderr.decode(),
                'output':sha(args[-2].read_bytes())}
        return process
    ns['run']=record
    ns['test'](w,native)
    return trials


def one_parent(w,native):
    calls=''.join(f'int {fn}(void){{return {value};}}\n' for fn,_,value in VERS)
    linkage='ALPHA_1 { global: aa; local: *; };\nBRAVO_2 { global: bb; } ALPHA_1;\nCHARLIE_3 { global: cc; } ALPHA_1;\n'
    (w/'family.c').write_text(calls)
    (w/'family.map').write_text(linkage)
    original=w/'family.so'
    subprocess.run(['cc','-fuse-ld=bfd','-shared','-fPIC','family.c','-Wl,--version-script=family.map,-rpath,/old,-soname,libfamily.so','-o',original],cwd=w,check=True)
    body=bytearray(original.read_bytes())
    rows=names(original)
    source,target=rows[2][0][0],rows[3][1][0]
    from struct import pack_into
    pack_into('<I',body,source+4,target-source)
    original.write_bytes(body)
    old=names(original)
    assert old[2][1]==old[3][1]
    prior=json.loads((here.parent/'version-count/parents.json').read_text())['shared']
    assert sha(body)==prior['source']
    expected=[[n for _,n in row] for row in old]
    for what,value in [('rpath','/some/new/library/path'),('soname','ALPHA_1')]:
        dst=w/'edited.so'
        subprocess.run([native,'--set-'+what,value,'--output',dst,original],check=True)
        assert subprocess.check_output([native,'--print-'+what,dst])==(value+'\n').encode()
        assert sha(dst.read_bytes())==prior['shared'][what]
        final=names(dst)
        assert final[2][1]==final[3][1] and [[n for _,n in row] for row in final]==expected
        subprocess.run([sys.executable,'-B',here.parent/'version-count/parents.py','--observe',dst],check=True)
    return prior['shared']


def compare(w,native,previous):
    assert sha(native.read_bytes())==native_sha and sha(previous.read_bytes())==SHARED
    groups={'native':{'previous':SHARED,'occurrences':native_sha}}
    for key,tool,digest in [('previous',previous,SHARED),('occurrences',native,native_sha)]:
        directory=w/key
        directory.mkdir()
        groups[key]=hierarchy(directory,tool,digest,key=='occurrences')
    for size in ['320','440']:
        assert groups['previous'][size]==groups['occurrences'][size]
    directory=w/'one-parent'
    directory.mkdir()
    groups['shared_parent']=one_parent(directory,native)
    raw=subprocess.check_output([sys.executable,'-B',here.parent/'package/moved.py',
                                 '--candidate',native,'--candidate-only'])
    received=json.loads(raw)
    prior=json.loads((here.parent/'typed-package.json').read_text())
    assert prior['subject']['sha256']==SHARED and received['subject']['sha256']==native_sha
    prior['subject']['sha256']=native_sha
    assert received==prior
    groups['lld_and_nix_receipt']=sha(raw)
    return groups


if __name__=='__main__':
    native=Path(sys.argv[1]).resolve()
    previous=here.parents[4]/'editor/.lake/build/bin/patchelf-versioned'
    with tempfile.TemporaryDirectory(prefix='patchelf-version-consumers-') as tmp:
        result=compare(Path(tmp),native,previous)
    text=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if len(sys.argv)==3:
        Path(sys.argv[2]).write_text(text)
    else:
        assert text==(here/'receipts.json').read_text()
