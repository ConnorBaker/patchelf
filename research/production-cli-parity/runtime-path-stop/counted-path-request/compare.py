"""Compare constructive output digests from two complete replay reports."""
import argparse,gzip,json,pathlib
p=argparse.ArgumentParser();p.add_argument('recorded',type=pathlib.Path);p.add_argument('fresh',type=pathlib.Path);a=p.parse_args()
def load(f):return json.loads(gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes())
def outputs(r):return {(x['family'],x['label'],x['mode']):x['constructed']['sha256'] for x in r['cases']}
assert outputs(load(a.recorded))==outputs(load(a.fresh))
print('PASS24 exact constructive output SHA256 matches')
