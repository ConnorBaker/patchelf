"""Exercise real cache creation and replacement with the produced note last or before the objects."""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from native import fixtures, loader

expected = [
    'd7584c728bcda90aa99634d715b29c0744bae6904bc9e027ed19ab420fcf31f6',
    'aecba36c2b543a7178a8b961b7dcdb30a47f7e88eb7ac7f6e268196e315e3d8f',
    '723ba00a3a92bcc0127066ea89782b03cdef34b6c4251a4a3cba36d0894bed61',
    '5bcc9cacb7e8c7e7b16c50e288fc7e4b44dc74749db8e5dbeb4daa4edba0dac0',
    '9e01ebaf3efbbacec11d1730d93ed507362a5782670235e3049f734e485c5cda',
]
names = [b'__do_global_dtors_aux_fini_array_entry', b'__frame_dummy_init_array_entry']
lex = struct.Struct('<IIQQQQIIQQ')

def sections(b):
    start, = struct.unpack_from('<Q', b, 40)
    width, count, strings = struct.unpack_from('<HHH', b, 58)
    assert width == lex.size
    rows = [lex.unpack_from(b,start+i*width) for i in range(count)]
    def string(pos): return b[pos:b.index(0,pos)]
    return start, rows, [string(rows[strings][4]+r[0]) for r in rows]

def permute(b):
    start, rows, labels = sections(b)
    a,j = labels.index(b'.note.ABI-tag'),labels.index(b'.note.nixos.ldcache')
    assert (a,j)==(2,28) and struct.unpack_from('<H',b,62)[0] not in (a,j)
    buf=bytearray(b)
    for s in rows:
        assert s[6] not in (a,j) and not (s[2]&64 and s[7] in (a,j)) and s[1]!=17
        if s[1] in (2,11):
            for pos in range(s[4],s[4]+s[5],s[9]):
                owner,=struct.unpack_from('<H',b,pos+6)
                if owner in (a,j):struct.pack_into('<H',buf,pos+6,a+j-owner)
    for dest,src in [(a,j),(j,a)]:lex.pack_into(buf,start+dest*lex.size,*rows[src])
    return buf

def observe(path):
    b=path.read_bytes();_,rows,labels=sections(b)
    table=labels.index(b'.symtab'); t=rows[table]; namepool=rows[t[6]][4]
    selected=[]
    for ordinal in (47,50):
        name,info,_,owner,va,n=struct.unpack_from('<IBBHQQ',b,t[4]+ordinal*t[9])
        s=rows[owner]; p=s[4]+va-s[3]
        assert b[namepool+name:b.index(0,namepool+name)]==names[len(selected)]
        assert info==1 and n==1 and labels[owner]==b'.dynamic' and s[3]<=va<s[3]+s[5]
        selected.append((ordinal,owner,va,p,b[p]))
    note=b'.note.nixos.ldcache'
    return (labels.index(note) if note in labels else None,table,selected)

def main():
    digest='fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8'
    archive=Path.home()/'.cache/patchelf-research/verified-native'/digest/'patchelf.zst'
    with tempfile.TemporaryDirectory(prefix='cache-ordinal-') as temp:
        d=Path(temp); tool=d/'editor'
        subprocess.run(['zstd','-dq',archive,'-o',tool],check=True)
        tool.chmod(0o700)
        assert hashlib.sha256(tool.read_bytes()).hexdigest()==digest
        fixtures(here.parents[4],d)
        raw,cached,normal,swapped,removed=[d/n for n in ('watch','cached','normal','swapped','removed')]
        def edit(src,out,args):
            before=src.read_bytes()
            process=subprocess.run([tool,*args,'--output',out,src],capture_output=True,check=True,cwd=d)
            assert before==src.read_bytes() and not process.stdout and not process.stderr
        edit(raw,cached,['--build-resolution-cache'])
        swapped.write_bytes(permute(cached.read_bytes()))
        args=['--replace-needed','libboth.so','libboth.so:x','--replace-needed','libother.so','libother.so:x']
        edit(cached,normal,args)
        edit(swapped,removed,args)
        for path,h in zip((raw,cached,normal,swapped,removed),expected):
            assert hashlib.sha256(path.read_bytes()).hexdigest()==h
            loader(path); print(path.name,observe(path),h)

        if len(sys.argv) == 2:
            for source in [cached, swapped]:
                dst = d / 'registered'
                sentinel = b'before cache transport'
                dst.write_bytes(sentinel)
                before = source.read_bytes()
                result = subprocess.run(
                    [sys.argv[1], '--run', here/'FileRun.lean', '25:47', '--', *args,
                     '--output', dst, source], capture_output=True, text=True)
                assert result.returncode == 1 and not result.stdout, result
                assert 'cache removal needs transport of enrolled symbol occurrences' in result.stderr, result
                assert before == source.read_bytes() and dst.read_bytes() == sentinel
                print(source.name, 'registered', result.returncode, result.stderr.strip())

if __name__=='__main__':main()
