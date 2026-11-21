"""Reopen the named cache control for each grouped action."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

stage, repo = map(Path, sys.argv[1:3])
reader = repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/replay.py'
scope = {'__file__':str(reader)}
exec(compile(reader.read_text().split('p=argparse.ArgumentParser()')[0],str(reader),'exec'),scope)
fixture = 'c72091d75:research/production-cli-parity/foreign-official-mips-pages/mode-only/native-799efe3a/named-cache.elf.gz'
raw = gzip.decompress(subprocess.check_output(['git','-C',repo,'cat-file','blob','ac01e99fb87229860dad6aac8e2dca515c12eeb4']))
summary = scope['summary']
data = {'source':summary(raw),'fixture':fixture,'cases':{}}
with tempfile.TemporaryDirectory() as t:
    src=Path(t)/'cached'; dst=Path(t)/'out'; src.write_bytes(raw)
    for binary in ['candidate','previous','reference']:
        for abi in ['sysv','linux']:
            for forced in [False,True]:
                flags=(['--force-rpath'] if forced else [])+['--set-os-abi',abi,'--set-rpath','$ORIGIN/libs']
                dst.write_bytes(b'sentinel'); dst.chmod(0o640)
                p=subprocess.run([stage/binary,*flags,'--output',dst,src],capture_output=True)
                out=dst.read_bytes()
                data['cases'][str((binary,abi,forced))]=[p.returncode,p.stdout.decode(),p.stderr.decode(),summary(out) if p.returncode==0 else out==b'sentinel',oct(dst.stat().st_mode&0o777)]
print(json.dumps(data,indent=2))
