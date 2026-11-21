"""Run the compiled fixed-address client and check the same admitted files."""
import gzip, hashlib, os, shutil, subprocess as sp, sys, tarfile
from pathlib import Path
here = Path(__file__).resolve().parent
repo, work, sdk, strip = map(Path, sys.argv[1:])
anchor = here.parent/"dynamic-anchor"
(work/"client").write_bytes(gzip.decompress((anchor/"client.gz").read_bytes()))
assert hashlib.sha256(strip.read_bytes()).hexdigest()=="a5446a5dc72ccd390ea9ad7a109fc8515c9174b624e45602e7a705edf7cef7ff"
sp.run([strip,"--strip-all","-o","stripped","client"],cwd=work,check=True)
with tarfile.open(here.parent.parent/"fixtures.tar.gz") as tar:
    for family in ["lld","gnu"]:
        (work/("original-"+family)).write_bytes(tar.extractfile(family+"/ordinary").read())
out=sp.check_output([sdk/"lean","-DwarningAsError=true",here/"ElectedCases.lean"],cwd=work)
assert out==(here/"cases.log").read_bytes(),out
for name,h in [("client","526e5c79d9b3511410c12f3b63df0ad65382bba7b5aef0b060b4fd0fc9678877"),("stripped","edcfc6db53fd21e991a167c74f9dd5442008ea6307f17c7d9bb9750d7873e8a1")]:
    assert hashlib.sha256((work/(name+"-elected")).read_bytes()).hexdigest()==h
print(out.decode(),end="")
elections=sp.check_output([sdk/"lean","-DwarningAsError=true",here/"Election.lean"],cwd=work)
assert elections==(here/"election.log").read_bytes(),elections
print(elections.decode(),end="")
sparse=sp.check_output([sdk/"lean","-DwarningAsError=true",here/"SparseRead.lean"],cwd=work)
assert sparse==(here/"sparse-read.log").read_bytes(),sparse
print(sparse.decode(),end="")
if os.getenv("ADD_GUEST_RECOVER"):
    lib=Path("cross-i386/prefix/usr/i686-linux-gnu/lib")
    kit=work/"kit"
    sp.run([sys.executable,os.environ["ADD_GUEST_RECOVER"],kit,"usr/bin/qemu-i386-static",str(lib/"ld-linux.so.2"),str(lib/"libc.so.6")],check=True)
    sp.run([sys.executable,here/"guest.py",work,kit/"usr/bin/qemu-i386-static",kit/lib],check=True)
