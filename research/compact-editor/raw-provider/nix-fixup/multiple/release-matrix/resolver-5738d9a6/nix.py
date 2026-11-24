"""Replay the same installed packages with the joined resolver and record its debug events."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
baseline,candidate,upstream,scanner,out=(Path(x).resolve() for x in sys.argv[1:])
pins=["3ee20ed4b3d0e7ce6518666d61c26a3e2e681d819cd8858e33ff127c9099371a",
      "56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407",
      "9783bd57beabda5be1485a7283d79079397c27bf3a6f6571cbe2f4c6a2090cd4"]
assert [hashlib.sha256(f.read_bytes()).hexdigest() for f in (baseline,candidate,upstream)]==pins
assert hashlib.sha256(scanner.read_bytes()).hexdigest()=="0f2d6bb31c9f5badffee5854ff60ab01dd60c22d222f62a105159c766a8f1ed1"
prior=here.parent/"paths-d19257ac5/nix.py"
assert hashlib.sha256(prior.read_bytes()).hexdigest()=="30279467e7ab11291f8aadda19d5459c1ab3d0cd4f1d018e2132556437351939"
source,count=re.subn(r"pins=\[.*?\]\n","pins="+repr(pins)+"\n",prior.read_text(),count=1,flags=re.S)
assert count==1
with TemporaryDirectory() as directory:
    temp=Path(directory)
    sys.argv=[str(prior),*map(str,[baseline,candidate,upstream,scanner,temp/"packages.gz"])]
    exec(compile(source,str(prior),"exec"),{"__file__":str(prior),"__name__":"__main__"})
    data=json.loads(gzip.decompress((temp/"packages.gz").read_bytes()))
    data["sources"].update(candidate="5738d9a6cb3bf873fc59cf5767314215174d5d77",previous="d19257ac571c896d2862883266ea23b64ceffc72")
    subprocess.run([sys.executable,"-B",here/"debug.py",baseline,candidate,upstream,temp/"debug.gz"],check=True)
    data["package_debug"]=json.loads(gzip.decompress((temp/"debug.gz").read_bytes()))
out.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
