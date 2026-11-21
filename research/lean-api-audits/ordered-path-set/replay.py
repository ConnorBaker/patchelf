"""Check the two research leaves on the authenticated 912 path-occurrence prefix."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, subprocess, tempfile
src = Path(__file__).resolve().parent
args = argparse.ArgumentParser()
args.add_argument('--lower', type=Path, required=True)
args.add_argument('--sdk', type=Path, required=True, help='Lean 4.29.1 bin directory')
opts = args.parse_args()
rows = json.loads(gzip.decompress((src/'lower.json.gz').read_bytes()))
for name, row in rows.items():
    f = opts.lower.resolve()/name.replace('.', '/')
    for suffix, digest in {'.lean': row['source'], **row['facets']}.items():
        assert hashlib.sha256(f.with_suffix(suffix).read_bytes()).hexdigest() == digest, name
    assert all(rows[k]['facets']['.olean'] == h for k, h in row['direct'].items())
with tempfile.TemporaryDirectory(prefix='ordered-path-set-') as work:
    env = dict(os.environ, PATH=str(opts.sdk.resolve())+':'+os.environ['PATH'],
               LEAN_PATH=work+':'+str(opts.lower.resolve()))
    for name in ['PathSet','Cases']:
        subprocess.run(['lean','-DwarningAsError=true','-o',Path(work)/(name+'.olean'),name+'.lean'],
                       check=True, env=env, cwd=src)
        subprocess.run(['leanchecker',name],check=True,env=env,cwd=src)
print(f'{len(rows)} bound production modules, two kernels, 23 executable controls.')
