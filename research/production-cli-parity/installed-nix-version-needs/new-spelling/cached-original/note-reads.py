"""Compare declared NOTE and local symbol value by reading both in the Nix process."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

probe, *files = [Path(arg).resolve() for arg in sys.argv[1:]]
rows = []
for file in files:
    data = file.read_bytes()
    shoff, = struct.unpack_from("<Q", data, 40)
    entsize, count = struct.unpack_from("<HH", data, 58)
    assert data[:6] == b"\x7fELF\x02\x01" and entsize == 64
    headers = [struct.unpack_from("<II4QII2Q", data, shoff + entsize*i) for i in range(count)]
    hits = []
    for h in headers:
        if h[1] != 2:
            continue
        names = headers[h[6]]
        strings = data[names[4]:names[4] + names[5]]
        for pos in range(h[4], h[4]+h[5], h[9]):
            name, info, _, idx, value, n = struct.unpack_from("<IBBHQQ", data, pos)
            if strings[name:strings.index(0, name)] == b"__abi_tag":
                owner = headers[idx]
                assert info == 1 and n == owner[5] == 32 and owner[1] == 7
                hits.append((value, owner[3], idx))
    (value, owner, idx), = hits
    env = {k:v for k,v in os.environ.items() if k not in ("LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT")}
    env.update(LD_PRELOAD=str(probe), SYMBOL_VALUE=hex(value), DECLARED_NOTE=hex(owner),
               NIX_USER_CONF_FILES="/dev/null")
    result = subprocess.run([file,"--extra-experimental-features","nix-command","--offline",
                             "--store","dummy://","store","info","--json"], env=env,
                            capture_output=True,text=True,check=True)
    reads = dict(line.split("=",1) for line in result.stderr.splitlines()
                 if line.startswith(("SYMBOL_VALUE=","DECLARED_NOTE=")))
    assert len(reads)==2 and all(len(v)==64 for v in reads.values())
    rows.append(dict(source=hashlib.sha256(data).hexdigest(),symbolVA=value,
                     declaredVA=owner,section=idx,reads=reads,guest=json.loads(result.stdout)))
print(json.dumps(rows,indent=2))
