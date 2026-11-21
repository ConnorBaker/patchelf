"""Check every focused result, including the decoded guest evidence and original digests."""
import gzip,json,sys
from pathlib import Path
stage,p=map(Path,sys.argv[1:])
for name in ('extents','previous-extents','ordinary','previous-ordinary','effects','direct','debug','matrix','guests','focused'):
    actual=stage/(name+'.json')
    if not actual.exists() and name in ('extents','ordinary'):
        actual=stage/('candidate-'+name+'.json')
    expected=json.loads(gzip.decompress((p/(name+'.json.gz')).read_bytes()))
    assert json.loads(actual.read_bytes())==expected,name
suite=json.loads(gzip.decompress((stage/'suite.json.gz').read_bytes()))
assert all(suite['same'].values())
