"""Run both real --add-debug-tag commands on equal bytes and check the complete outputs."""
import argparse
import hashlib
from pathlib import Path
from statistics import median
import struct
import subprocess
import tempfile
from time import monotonic_ns


def inputs(directory):
    c = Path(__file__).resolve().parents[1]/'fixture.c'
    for name, spare, used in [('small',2,0),('early',65536,0),('long',65536,16384),('late',65536,65528)]:
        path = directory/name
        subprocess.run(['cc','-shared','-nostdlib','-fPIC',c,f'-Wl,--spare-dynamic-tags={spare},-soname,libfixture.so',
                        '-o',path],check=True)
        raw = bytearray(path.read_bytes())
        assert raw[:6]==b'\x7fELF\x02\x01'
        ph = struct.unpack_from('<Q',raw,32)[0]
        stride,count = struct.unpack_from('<HH',raw,54)
        dyn, = [pos for pos in range(ph,ph+count*stride,stride) if struct.unpack_from('<I',raw,pos)[0]==2]
        start = struct.unpack_from('<Q',raw,dyn+8)[0]
        length = struct.unpack_from('<Q',raw,dyn+32)[0]
        stop = next(pos for pos in range(start,start+length,16) if raw[pos:pos+8]==bytes(8))
        for i in range(used):
            struct.pack_into('<QQ',raw,stop,0x60001000,i)
            stop+=16
        assert stop+32<=start+length
        struct.pack_into('<QQ',raw,stop,0,0x5a5a)
        raw[stop+16:start+length] = b'\xab'*(start+length-stop-16)
        path.write_bytes(raw)
        expected = raw[:start]+struct.pack('<QQ',21,0)+raw[start:stop+16]+raw[stop+32:]
        yield name,path,length,(stop-start)//16+1,expected


def measure(old, new, repeat=5):
    with tempfile.TemporaryDirectory(prefix='debug-scan-cli-') as tmp:
        d=Path(tmp)
        for name,src,size,count,expected in inputs(d):
            samples={0:[],1:[]}
            for turn in range(repeat):
                for which in (turn%2,1-turn%2):
                    tool=(old,new)[which]
                    out=d/(str(which)+'.edited')
                    now=monotonic_ns()
                    subprocess.run([tool,'--add-debug-tag','--output',out,src],check=True,capture_output=True,timeout=90)
                    samples[which].append((monotonic_ns()-now)/1e6)
                    assert out.read_bytes()==expected, (name,which)
            print(name,'extent',size,'rows through NULL',count,'whole-file SHA',hashlib.sha256(expected).hexdigest(),
                  'median ms',*[round(median(samples[i]),2) for i in (0,1)],flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('old',type=Path); p.add_argument('new',type=Path)
    p.add_argument('--repeat',type=int,default=5)
    a=p.parse_args()
    measure(a.old.resolve(),a.new.resolve(),a.repeat)
