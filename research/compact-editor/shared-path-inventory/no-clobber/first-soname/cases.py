"""Exercise incumbent, empty and growing SONAME through the public file and package readers."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay as inputs
from comparison import sections


def dynamic(data):
    table = next(r for r in sections(data)[2] if r[1] == 6)
    rows = []
    for at in range(table[4], table[4]+table[5], 16):
        rows.append(struct.unpack_from('<QQ', data, at))
        if rows[-1][0] == 0:
            return table, rows
    raise ValueError('unterminated DYNAMIC')


def enroll(path, role):
    data = bytearray(path.read_bytes())
    table, rows = dynamic(data)
    ss = sections(data)[2]
    for sym in [s for s in ss if s[1] in (2, 11)]:
        names = ss[sym[6]][4]
        pos, = [at for at in range(sym[4],sym[4]+sym[5],sym[9]) if
                data.startswith(b'retained_first\0',names+struct.unpack_from('<I',data,at)[0])]
        va, length = {'first':(table[3],13), 'table':(table[3],len(rows)*16),
                      'stop':(table[3]+(len(rows)-1)*16,8)}[role]
        struct.pack_into('<HQQ',data,pos+6,ss.index(table),va,length)
    path.write_bytes(data)


def guest(path):
    raw, status = subprocess.check_output([sys.executable,'-c',inputs.GUEST,path],text=True).split()
    return bytes.fromhex(raw)[:13],int(status)


def edits(tool, name, src, out):
    def apply(flags):
        out.write_bytes(b'untouched')
        res = subprocess.run([tool,*flags,'--set-soname',name,'--output',out,src],capture_output=True)
        return res.returncode, res.stdout, res.stderr, out.read_bytes()
    bare = apply([])
    combined = apply(['--print-soname','--print-needed'])
    assert not bare[1] and combined[0] == bare[0] and combined[2:] == bare[2:]
    expected = subprocess.check_output([tool,'--print-soname',src])
    if bare[0]:
        assert bare[3] == b'untouched'
    else:
        expected += subprocess.check_output([tool,'--print-needed',out])
        assert subprocess.check_output([tool,'--print-soname',out]) == ((name+'\n').encode() if name else b'')
        assert [t for t,_ in dynamic(bare[3])[1]].count(14) == 1
    assert combined[1] == expected
    return bare


def compare(d, baseline, candidate, reference):
    for args in (['--set-soname'],['--set-soname','libwithoutinput.so']):
        records = [subprocess.run([tool,*args],capture_output=True) for tool in (baseline,candidate,reference)]
        assert all(r.returncode == 1 and not r.stdout for r in records)
        assert records[0].stderr == records[1].stderr
        print('incomplete argv',len(args),'Lean / C++:',records[1].stderr.decode().strip(),'/',records[2].stderr.decode().strip())
    for role in ('private','first','stop','table'):
        source = d/(role+'.so')
        inputs.build(source,registered=role!='private',first_needed=True,
                     arrange=None if role=='private' else lambda f: enroll(f,role))
        before = source.read_bytes()
        fixed = guest(source)
        assert fixed[1] == 1 and dynamic(before)[1][0][0] == 1
        for name in ('/old/search','','libnew-provider-1.so','x'*256):
            prior = edits(baseline,name,source,d/'prior.so')
            out = d/'chosen.so'
            actual = edits(candidate,name,source,out)
            if role in ('stop','table'):
                assert prior == actual and prior[0]==1 and prior[2], (role,name,prior[:3],actual[:3])
            else:
                if role=='private':
                    assert prior == actual and actual[0]==0
                else:
                    assert prior[0] and b'retained reader' in prior[2] and actual[0]==0, (name,prior[:3],actual[:3])
                rows = dynamic(out.read_bytes())[1]
                at = next(i for i,r in enumerate(rows) if r[0]==14)
                assert at == (0 if role=='private' else len(rows)-2)
                reading,status = guest(out)
                assert (reading == fixed[0]) == (role=='first') and status == (role=='first')
                again = edits(candidate,name,out,d/'repeat.so')
                assert again[0]==0 and again[3]==actual[3]
                if not name:
                    assert edits(candidate,'libafterempty.so',out,d/'from-empty.so')[0]==0
            ref = edits(reference,name,source,d/'cpp.so')
            assert ref[0]==0
            print(role,repr(name if len(name)<32 else '256 bytes'),'status',prior[0],actual[0],ref[0],
                  'package',guest(out)[1] if not actual[0] else 'refused',guest(d/'cpp.so')[1],*actual[2].decode().splitlines(),flush=True)
        assert source.read_bytes()==before


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp),*(Path(arg).resolve() for arg in sys.argv[1:]))
