"""Recover the original four package inputs, verifying their content hashes."""
import gzip,hashlib,json,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
repo,dest=map(Path,sys.argv[1:3]);dest.mkdir(parents=True,exist_ok=True)
bs=gzip.decompress(subprocess.check_output(['git','-C',repo,'show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz']))
assert bs[772:780]==bytes(8)
bs=bs[:772]+bytes.fromhex('01000000cd000000')+bs[780:]
provider=gzip.decompress((here/'provider-prepared.gz').read_bytes())
for name,data,offset in [('free.elf',bs,None),('occupied.elf',bs,2008),('provider.elf.prepared',provider,None),('provider.elf.occupied',provider,1957)]:
    if offset is not None:
        assert data[offset]==0;data=data[:offset]+b'\x01'+data[offset+1:]
    assert hashlib.sha256(data).hexdigest()==json.loads((here/'inputs.json').read_text())[name]
    (dest/name).write_bytes(data)
