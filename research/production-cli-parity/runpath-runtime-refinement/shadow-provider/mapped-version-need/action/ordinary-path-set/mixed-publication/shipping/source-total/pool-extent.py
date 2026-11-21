"""Distinguish the declared version-string boundary from the candidate's scan budget."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("fixture", "editor", "qemu", "sysroot", "lean", "interfaces"):
    parser.add_argument(key,type=Path)
args = parser.parse_args()
assert hashlib.sha256(args.editor.read_bytes()).hexdigest() == "c5f0be9097aefe027baf43691c54b194a8a67cbea0c477401607826d8754b662"
with tempfile.TemporaryDirectory() as scratch, tarfile.open(args.fixture) as kit:
    work = Path(scratch)
    seed = kit.extractfile("one").read()
    assert hashlib.sha256(seed).hexdigest() == "654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    assert struct.unpack_from("<II",seed,0x6f84) == (10,64)
    original = seed.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0")
    for folder,dso,filename in [("b","old.so","libchoice.so"),("a","both.so","VER_2")]:
        (work/folder).mkdir()
        (work/folder/filename).write_bytes(kit.extractfile(dso).read())
    observed = []
    def guest(file):
        file.chmod(0o755)
        codes = [subprocess.run([args.qemu,"-L",args.sysroot,*bind,file],capture_output=True,
                                env={"PATH":"/usr/bin:/bin","LC_ALL":"C"}).returncode
                 for bind in ([],["-E","LD_BIND_NOW=1"])]
        assert codes[0] == codes[1]
        return codes[0]
    for extent in [64,65,255,256,257,320,63]:
        src = work/f"{extent}.src"
        dst = work/f"{extent}.out"
        data = bytearray(original)
        struct.pack_into("<I",data,0x6f88,extent)
        src.write_bytes(data)
        dst.write_bytes(b"sentinel")
        cli = subprocess.run([args.editor,"--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so",
                              "VER_2","--output",dst,src],capture_output=True)
        accepted = 64 <= extent <= 256
        assert cli.returncode == int(not accepted) and src.read_bytes() == data
        if accepted:
            assert struct.unpack_from("<I",dst.read_bytes(),0x6f60)[0] == 31
        else:
            assert dst.read_bytes() == b"sentinel"
            assert cli.stderr.strip() == b"patchelf: distinct runtime DYNAMIC rows require another placement"
            witness = bytearray((work/"64.out").read_bytes())
            struct.pack_into("<I",witness,0x6f88,extent)
            dst.write_bytes(witness)
        old, new = guest(src), guest(dst)
        assert (old,new) == (35,88), (extent,old,new)
        probe = subprocess.run([args.lean,Path(__file__).with_name("PathStorageReads.lean")],
                               env=dict(os.environ,LEAN_PATH=str(args.interfaces.resolve()),
                                        PATH_STORAGE_CASES=str(work/str(extent))),text=True,capture_output=True)
        assert (probe.returncode == 0) == (extent>=64), (extent,probe.stdout,probe.stderr)
        print(extent, "public",cli.returncode,"original guest",old,
              "emitted guest" if accepted else "constructed guest",new,
              "role readback", "pass" if probe.returncode==0 else "refuse")
