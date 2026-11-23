"""Replay the same generated native property input under each named editor."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('editors', type=Path, nargs='+')
args=parser.parse_args()
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    with tarfile.open(Path(__file__).with_name('case13.tar.xz')) as t:
        for name in ('app','libdep.so.0'):
            (w/name).write_bytes(t.extractfile(name).read())
    app=w/'app'
    raw=app.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='2e45a1c5319bfba472949d729a640f1fff59ceb3611c4b473cdcb6a7dfd27885'
    app.chmod(0o755)
    off=struct.unpack_from('<Q',raw,32)[0]
    ent,num=struct.unpack_from('<HH',raw,54)
    loads=[p for p in struct.iter_unpack('<II6Q',raw[off:off+ent*num]) if p[0]==1]
    for page in (4096,8192,16384,32768,65536):
        assert all(p[3]%page==p[2]%page for p in loads)
        for pos,size in [(0,64),(off,ent*num)]:
            # Compare origins of each readable page contribution covering these bytes.
            mapped=[p for p in loads if p[3]//page<=pos//page and
                    (pos+size-1)//page<=(p[3]+p[6]-1)//page]
            assert mapped and all(p[1]&4 and pos+size <= p[3]+p[5] and
                       p[2]//page*page+pos-(p[3]//page*page)==pos for p in mapped)
    dep='lib'+'r'*200+'.so.0'
    # Keep two physically distinct DSOs so the extra dependency is genuinely loadable.
    (w/dep).write_bytes((w/'libdep.so.0').read_bytes())
    def launch(file):
        p=subprocess.run([file],env=dict(os.environ,LD_LIBRARY_PATH=str(w),LD_WARN='1',LD_BIND_NOW='1'),capture_output=True)
        assert (p.returncode,p.stdout,p.stderr)==(0,b'42',b'')
    launch(app)
    for tool in args.editors:
        out=w/'issued';out.write_bytes(b'prior');out.chmod(0o755)
        p=subprocess.run([tool.resolve(),'--add-needed',dep,'--output',out,app],capture_output=True)
        if p.returncode:
            assert out.read_bytes()==b'prior'
            print(tool.name,p.returncode,p.stderr.decode().strip())
        else:
            launch(out)
            rows=subprocess.check_output([tool.resolve(),'--print-needed',out],text=True).splitlines()
            assert rows[0]==dep
            print(tool.name,'admitted; package printed 42')
