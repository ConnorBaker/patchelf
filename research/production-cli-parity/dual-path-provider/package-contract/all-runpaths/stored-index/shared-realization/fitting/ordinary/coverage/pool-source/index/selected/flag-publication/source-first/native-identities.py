"""Check destination effects for the unchanged ordinary FORCE operand on a real package."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(archive, fixtures):
    records = {}
    with tempfile.TemporaryDirectory(prefix="patchelf-source-first-native-") as tmp:
        tmp = Path(tmp)
        exe = tmp/"patchelf"
        with exe.open("wb") as out:
            subprocess.run(["zstd","-dc",archive],stdout=out,check=True)
        assert digest(exe)=="1c02bc1a2362f6d6af0de094bce1b7c07e9cd2b78dd2c7ce35f25ae788736f85"
        exe.chmod(0o700)
        for name, raw in [("43","$ORIGIN/"),("43.written","$ORIGIN/../lib"),("43.qualified","$ORIGIN/../lib")]:
            src = tmp/"source"
            shutil.copyfile(fixtures/name,src)
            src.chmod(0o640)
            os.utime(src,ns=(1_500_000_000,1_500_000_000))
            before = src.stat()
            cmd = [exe,"--force-rpath","--set-rpath",raw]
            normal = subprocess.run([*cmd,src],capture_output=True,check=True)
            after = src.stat()
            dest = tmp/("out-"+name)
            copied = subprocess.run([*cmd,"--output",dest,src],capture_output=True,check=True)
            records[name] = {"unchangedBytes": digest(src)==digest(fixtures/name),
                             "unchangedMtime": before.st_mtime_ns==after.st_mtime_ns,
                             "unchangedMode": stat.S_IMODE(before.st_mode)==stat.S_IMODE(after.st_mode),
                             "stderr": normal.stderr.decode(), "copyStderr":copied.stderr.decode(),
                             "copyEqualsSource":digest(dest)==digest(src),
                             "freshExecutable":os.access(dest,os.X_OK)}
    return records

if __name__=="__main__":
    print(json.dumps(replay(*map(Path,sys.argv[1:])),indent=2))
