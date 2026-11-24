"""Compare ordered section elections on an independently linked relocatable package."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

def run(args, **kw):
    return subprocess.run(args, capture_output=True, **kw)

def build(root):
    (root/'lib').mkdir()
    subprocess.run(['cc','-shared','-fPIC','-xc','-','-Wl,-soname,libprovider.so','-o',root/'lib/libprovider.so'],
                   input=b'int read_provider(void) { return 73; }', check=True)
    (root/'version.map').write_text('PKG_1 { global: read_package; local: *; };\n')
    subprocess.run(['cc','-shared','-fPIC','-xc','-','-o',root/'orig.so','-L'+str(root/'lib'),'-lprovider',
                    '-Wl,-soname,libpackage.so','-Wl,-rpath,$ORIGIN/lib','-Wl,--version-script='+str(root/'version.map')],
                   input=b'extern int read_provider(void); int read_package(void) { return read_provider(); }',check=True)
    (root/'newnames').write_text('read_package moved_call\n')

def variants(src):
    raw=src.read_bytes()
    assert raw[:6]==b'\x7fELF\x02\x01'
    shoff=struct.unpack_from('<Q',raw,40)[0]
    stride,n,idx=struct.unpack_from('<HHH',raw,58)
    base=struct.unpack_from('<Q',raw,shoff+stride*idx+24)[0]
    def label(i):
        off=struct.unpack_from('<I',raw,shoff+stride*i)[0]
        return raw[base+off:raw.index(b'\0',base+off)]
    entries={label(i):shoff+stride*i for i in range(n)}
    def change(pos,value):
        changed=bytearray(raw);struct.pack_into('<I',changed,pos,value);return changed
    yield 'original',raw
    assert entries[b'.comment'] > max(entries[b'.dynamic'],entries[b'.dynstr'],entries[b'.gnu.version'])
    duplicate=change(entries[b'.comment'],struct.unpack_from('<I',raw,entries[b'.dynstr'])[0])
    def all_names(data):
        length=struct.unpack_from('<Q',data,shoff+stride*idx+32)[0]
        for i in range(1,n):
            pos=shoff+stride*i
            k=struct.unpack_from('<I',data,pos)[0]
            if k>=length:raise ValueError('invalid section name')
            yield data[base+k:data.index(b'\0',base+k,base+length)],pos
    elected=[pos for name,pos in all_names(duplicate) if name==b'.dynstr']
    assert elected==[entries[b'.dynstr'],entries[b'.comment']]
    assert struct.unpack_from('<I',duplicate,elected[0]+4)[0]==3
    assert struct.unpack_from('<I',duplicate,elected[-1]+4)[0]==1
    yield 'duplicate',duplicate
    late=change(entries[b'.comment'],0xffffffff)
    assert next(pos for name,pos in all_names(late) if name==b'.dynstr')==entries[b'.dynstr']
    try:list(all_names(late))
    except ValueError:pass
    else:raise AssertionError('eagerly evaluating all section names should fail')
    yield 'bad-after',late
    first=shoff+stride
    assert first < min(entries[b'.dynamic'],entries[b'.dynstr'])
    yield 'bad-before',change(first,0xffffffff)

def guest(p, name='read_package'):
    return run([sys.executable,'-c','import ctypes,sys;sys.exit(getattr(ctypes.CDLL(sys.argv[1]),sys.argv[2])())',str(p),name]).returncode

def compare(before,after):
    summary={}
    with tempfile.TemporaryDirectory() as t:
        root=Path(t); build(root)
        for label,data in variants(root/'orig.so'):
            src=root/(label+'.so');src.write_bytes(data)
            assert guest(src)==73
            rows={}
            commands={
                'path':['--print-rpath'], 'soname':['--print-soname'], 'needed':['--print-needed'],
                'kept-path':['--no-clobber-old-sections','--set-rpath','$ORIGIN/lib'],
                'kept-changed':['--no-clobber-old-sections','--set-rpath','$ORIGIN/lib/'],
                'kept-add':['--no-clobber-old-sections','--add-needed','libprovider.so'],
                'clear':['--clear-symbol-version','read_package'],
                'rename':['--rename-dynamic-symbols',str(root/'newnames')]}
            for key,options in commands.items():
                observed=[]
                for i,cmd in enumerate([before,after]):
                    dest=root/(f'{i}-'+label+'-'+key+'.so');dest.write_bytes(b'sentinel')
                    result=run([cmd,*options,'--output',dest,src])
                    out=dest.read_bytes()
                    status=guest(dest,'moved_call' if key=='rename' else 'read_package') if result.returncode==0 else None
                    observed.append((result.returncode,result.stdout,result.stderr,out,status))
                assert observed[0]==observed[1],(label,key)
                rc,stdout,stderr,out,status=observed[1]
                if rc==0:assert status==73
                else:assert out==b'sentinel'
                rows[key]=dict(code=rc,stdout=stdout.decode(),stderr=stderr.decode(),published=rc==0,guest=status)
            summary[label]=rows
        assert summary['bad-after']['path']['stdout']=='$ORIGIN/lib\n'
        assert summary['bad-before']['path']['code']==1
        assert summary['duplicate']['path']['stdout']=='$ORIGIN/lib\n'
        os.rename(root/'lib/libprovider.so', root/'lib/withdrawn')
        assert all(guest(root/(s+'.so'))!=73 for s in summary)
    return summary

if __name__=='__main__':
    print(json.dumps(compare(*(str(Path(s).resolve()) for s in sys.argv[1:])),indent=2))
