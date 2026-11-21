"""Rebuild the proof from immutable inputs over the selected f400 class product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('--product', required=True, type=Path, help='bound src (or lean) and lib subdirectories')
parser.add_argument('--sdk-bin', required=True, type=Path)
parser.add_argument('--profile', choices=['legacy','slim','resolved'],default='legacy')
args = parser.parse_args()
here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
product = args.product.resolve()
sdk = args.sdk_bin.resolve()
ledger = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
variant=here/'resolved'
modern=args.profile!='legacy'
if modern: ledger=json.loads(gzip.decompress((variant/(args.profile+'-bindings.json.gz')).read_bytes()))
refs = json.loads(gzip.decompress((here/'sources.json.gz').read_bytes()))
sha = lambda b: hashlib.sha256(b).hexdigest()

def git(rev, path):
    return subprocess.check_output(['git', '-C', repo, 'show', rev+':'+path])

def samples(work, dest):
    base = 'research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/'
    for name in ['fixtures.py','provider-prepared.gz','inputs.json']:
        (work/name).write_bytes(git('8d7683ef2f9375d7602b9f435108fb4ffeab51ae', base+name))
    subprocess.run(['python3', work/'fixtures.py', repo, dest], check=True)
    shared = {}
    exec(git('8d7683ef2f9375d7602b9f435108fb4ffeab51ae', base+'replay.py').decode().split('def main(t):')[0], shared)
    original = (dest/'free.elf').read_bytes()
    for name in ['cache','split-different','split-order','two-active','watch-high','watch-low']:
        (dest/name).write_bytes(shared['prepare'](original,name))
    for name, off in [('versym-low',556), ('versym-high',558), ('versym-equal-bindings',544)]:
        b = bytearray(original)
        struct.pack_into('<I',b,760,0x400000+off)
        if name == 'versym-equal-bindings':
            b[1348:1360] = b[1332:1344]
            struct.pack_into('<H',b,1338,15)
            struct.pack_into('<H',b,1354,29)
        (dest/name).write_bytes(b)
    for name,h in json.loads((here/'fixtures.json').read_text()).items():
        assert sha((dest/name).read_bytes()) == h, name

with tempfile.TemporaryDirectory(prefix='mips-mode-guards-') as tmp:
    work = Path(tmp)
    src,lib,fixtures = (work/n for n in ('src','lib','fixtures'))
    for d in (src,lib,fixtures): d.mkdir()
    for name,r in refs.items():
        if 'commit' in r: data = git(r['commit'],r['path'])
        elif 'gzip' in r: data = gzip.decompress((here/r['gzip']).read_bytes())
        else: data = (here/r['file']).read_bytes()
        (src/(name+'.lean')).write_bytes(data)
    subprocess.run(['patch','-s','-p1'], cwd=src, input=gzip.decompress((here/'derived.patch.gz').read_bytes()),check=True)
    overrides={}
    extra={}
    if modern:
        overrides=json.loads((variant/'overrides.json').read_text())[args.profile]
        extra=json.loads((variant/(args.profile+'-facets.json')).read_text())
        for name,patch in overrides.items():
            (src/(name+'.lean')).write_bytes((variant/'source'/(name+'.lean')).read_bytes())
            if patch:
                subprocess.run(['patch','-s','-p1'],cwd=src,input=gzip.decompress((variant/patch).read_bytes()),check=True)
    env = dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib)+':'+str(product/'lib'))
    samples(work,fixtures)
    sources = product/('src' if (product/'src').is_dir() else 'lean')
    for name,r in ledger.items():
        supplemental = name in refs or name in overrides
        rel = Path(*name.split('.'))
        path = (src if supplemental else sources)/rel.with_suffix('.lean')
        obj = (lib if supplemental else product/'lib')/rel.with_suffix('.olean')
        assert sha(path.read_bytes()) == r['source'], name
        deps = subprocess.check_output([sdk/'lean','--deps',path], env=env,text=True).splitlines()
        direct = {}
        for d in map(Path,deps):
            if d.is_relative_to(sdk.parent): continue
            tier = lib if d.is_relative_to(lib) else product/'lib'
            dep = '.'.join(d.relative_to(tier).with_suffix('').parts)
            direct[dep] = sha(d.read_bytes())
        assert direct == r['direct'], (name,direct,r['direct'])
        if supplemental:
            subprocess.run([sdk/'lean','--root',src,'-DwarningAsError=true','-o',obj,path],env=env,check=True)
        assert sha(obj.read_bytes()) == r['artifact'], name
        for suffix,digest in extra.get(name,{}).items():
            assert sha(obj.with_suffix(suffix).read_bytes()) == digest,(name,suffix)
    subprocess.run([sdk/'leanchecker','ModeVersionGuards'],env=env,check=True)
    driver = src/'Driver.lean'
    driver.write_text('import GuardCases\n#eval ModeVersions.runCases '+json.dumps([str(i) for i in sorted(fixtures.iterdir())])+'\n')
    out = subprocess.check_output([sdk/'lean','--root',src,driver],env=env,text=True)
    assert out == ((variant if args.profile=='resolved' else here)/'controls.log').read_text(),out
    if args.profile=='resolved':
        inclusion = src/'Inclusion.lean'
        inclusion.write_bytes((variant/'source/Inclusion.lean').read_bytes())
        subprocess.run([sdk/'lean','--root',src,'-DwarningAsError=true','-o',lib/'Inclusion.olean',inclusion],env=env,check=True)
        assert sha((lib/'Inclusion.olean').read_bytes()) == 'c342cbceade6429347c8d93e38ffe1a8168e47bc004775243048142cd5f866e4'
        subprocess.run([sdk/'leanchecker','Inclusion'],env=env,check=True)
        other=fixtures/'versym-distinct-request'
        b=bytearray((fixtures/'versym-equal-bindings').read_bytes())
        b[1348] ^= 1
        other.write_bytes(b)
        assert sha(b) == 'a192abb578d3c024bdad50ea6e1ad34caf4eb0074414b0aac8d614c7b2491db9'
        driver.write_text('import GuardCases\n#eval ModeVersions.runCases '+json.dumps([str(other)])+'\n')
        distinct=subprocess.check_output([sdk/'lean','--root',src,driver],env=env,text=True)
        assert distinct==(variant/'distinct.log').read_text(), distinct
        out+=distinct
    print(f'{len(ledger)} source and artifact hashes, {sum(len(x["direct"]) for x in ledger.values())} imports, kernel and {len(out.splitlines())} cases passed.')
