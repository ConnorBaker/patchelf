"""Generate three controls from the pinned installed libzstd, into a fresh directory."""
from pathlib import Path
import hashlib,json,struct,sys
src,d=map(Path,sys.argv[1:])
data=src.read_bytes()
assert hashlib.sha256(data).hexdigest()==json.loads((Path(__file__).resolve().parent.parent/'results.json').read_text())['original_sha256']
d.mkdir(parents=True,exist_ok=False)
for name,tag,value in [('word',0x6ffffff0,0x10f392),('slack',0x6ffffff0,0xf0068),('missing',24,0xad4e)]:
    b=bytearray(data)
    assert struct.unpack_from('<QQ',b,0xff480)==(0x6ffffff0,0xad4e)
    struct.pack_into('<QQ',b,0xff480,tag,value)
    (d/name).write_bytes(b)
