"""Query the actual Nix output-reference scanner with both original inputs retained."""
import json,subprocess,hashlib
from pathlib import Path

d=Path.cwd()
P,Q=[(d/name).read_text().strip() for name in ('storepath','overridepath')]
def command(args):return subprocess.run(args,capture_output=True,text=True,check=True).stdout.strip()
def scan(name):
 f=(d/name).resolve()
 expr='''builtins.derivation {
 name = "cache-word-scan"; system = builtins.currentSystem; builder = "/bin/sh";
 args = [ "-ec" "/usr/bin/cp \\"$src\\" \\"$out\\"" ];
 src = builtins.path { path = FILE; name = "input"; };
 wanted = builtins.storePath P;
 cached = builtins.storePath Q;
}'''.replace('FILE',str(f)).replace(' P;', ' '+json.dumps(P)+';').replace(' Q;', ' '+json.dumps(Q)+';')
 (d/'scan.nix').write_text(expr)
 out=command(['nix-build','--option','sandbox','false','--no-out-link',str(d/'scan.nix')])
 refs=command(['nix-store','--query','--references',out]).splitlines()
 b=f.read_bytes()
 keys=[Path(z).name.split('-')[0].encode() for z in (P,Q)]
 counts=[b.count(key) for key in keys]
 assert [x in refs for x in (P,Q)]==[bool(x) for x in counts],(name,counts,refs)
 return dict(name=name,sha256=hashlib.sha256(b).hexdigest(),storeOutput=out,refs=refs,counts=counts)
fs=['exact-runtime.watch','exact-runtime.watch.changed.f676','exact-runtime.watch.changed.cpp','published-then-hide.so','published-then-scrub.so','owner-hidden.watch.changed.f676','scrubbed.watch.changed.f676']
rows=[scan(f) for f in fs]
assert all(x['counts'][0] for x in rows)
assert [x['counts'][1]>0 for x in rows]==[True,False,True,True,False,True,False]
(d/'scans.json').write_text(json.dumps({'P':P,'Q':Q,'rows':rows},indent=2)+'\n')
for r in rows:print(r['name'],r['sha256'][:8],r['counts'],r['refs'])
