"""Run the existing package comparison on the joined release with a terminated two-pair map."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent.parent
prior = root/"reads-78b0b97fa/nix.py"
assert hashlib.sha256(prior.read_bytes()).hexdigest() == "2e98705189baecdf0ddd423c136a8854e61897423b0a4fdef516e1a4dcc4b97d"
source = prior.read_text()
old = ["c6b73ae407e7af7e0b5e48e46ae085f846f1fb4bfb60b65a7a06cbd8a3ccf1b3",
       "c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a",
       "16472cf314b09a0c4851cbea29480702b9dd5a9da3ea649908ec2f08d4949137"]
new = [old[1],"889928b7118bd979ba1380d97d3a203014d5bae4c8ca3eba469bf2a75adaf10b",
       "9106d89d4754a2beaa0713794a95c7a524a6395fe07a3feb2cfbdca6672a8c68"]
for before, after in reversed(list(zip(old,new))):
    assert source.count(before)==1
    source=source.replace(before,after)
# Every editor in this comparison can publish the changed flagged rename.
start = source.index('            if label == "previous" and mode == "keep":')
stop = source.index('            assert p.returncode == 0',start)
source = source[:start]+source[stop:]
before = 'mapping.write_text("compress2 "+fresh+"\\n")'
mapping = "compress2 private_package_compress2\n\nuncompress private_unused_uncompress\n"
assert source.count(before)==1
source=source.replace(before,"mapping.write_text("+repr(mapping)+")")
exec(compile(source,str(prior),"exec"),{"__file__":str(prior),"__name__":"__main__"})
receipt = Path(sys.argv[-1])
data = json.loads(gzip.decompress(receipt.read_bytes()))
data["symbol_map"] = mapping
data["sources"] = {"candidate":"1621f48b80cfb7032170476f48c108aba22ed255",
                   "previous":"78b0b97facd9d0bc983b895e70ba3f2650751417",
                   "upstream":"2b4b49d36b62690860414dd127f567be4f1f3208"}
receipt.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
