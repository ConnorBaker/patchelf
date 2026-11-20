"""Check the old 128 and the erase-only 151 source/olean binding graphs; no Lake or native build."""
import argparse, contextlib, gzip, hashlib, io, json, os, runpy, subprocess, sys, tarfile, tempfile
from pathlib import Path
from unittest.mock import patch
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--cases',action='store_true')
for op in ('repo', 'sdk', 'base', 'cli'):
    p.add_argument('--' + op, type=Path, required=op in ('repo', 'sdk'))
a = p.parse_args()
repo, sdk, here = a.repo.resolve(), a.sdk.resolve(), Path(__file__).resolve().parent
def git(rev, path):
    return subprocess.check_output(['git','-C',repo,'show',rev + ':' + path])
def check(p, h):
    assert hashlib.sha256(p.read_bytes()).hexdigest() == h, str(p)
packet = 'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command'
archive = packet + '/read-sharing/two-modes/original-imports/indexed-projections/section-total-evidence.tar.gz'
g = json.loads((here/'final-bindings.json').read_text())
routes = json.loads((here/'sources.json').read_text())
def stem(n, s):
    return Path(*n.split('.')).with_suffix(s)
with tempfile.TemporaryDirectory(prefix='joint-note-sections-') as tmp:
    w=Path(tmp)
    with tarfile.open(fileobj=io.BytesIO(git('9e9ae5ff3',archive))) as t:
        t.extractall(w,filter='data')
    target=w/'section-total-source'
    if a.base:
        base=a.base.resolve()
    else:
        argv=[str(target/'replay.py'),'--repo',str(repo),'--sdk',str(sdk)]
        if a.cli: argv+=['--cli',str(a.cli.resolve())]
        with patch.object(sys,'argv',argv), patch.object(tempfile,'TemporaryDirectory',return_value=contextlib.nullcontext(tmp)):
            runpy.run_path(str(target/'replay.py'),run_name='__main__')
        base=w/'base'
    prev=json.loads((target/'bindings.json').read_text())
    old=json.loads(gzip.decompress((repo/packet/'closure.json.gz').read_bytes()))
    for n,r in prev.items():
        check(base/'src'/stem(n,'.lean'),r['source'])
        check(base/'lib'/stem(n,'.olean'),r['olean'])
        for i,h in r['direct'].items():check(base/'lib'/stem(i,'.olean'),h)
        if n in old:
            for f,h in old[n]['sdk'].items():check(sdk/f,h)
            if r['source']==old[n]['sourceSha']:
                for ext,h in old[n]['facets'].items():
                    if ext!='.olean':check(base/'lib'/stem(n,ext),h)
    out=w/'joint';out.mkdir()
    env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(out)+':'+str(base/'lib'))
    def resolved(n,s):
        path=stem(n,s)
        return out/path if (out/path).exists() else base/('src' if s=='.lean' else 'lib')/path
    for n,(ref,path,edit) in routes.items():
        data=(here/path).read_bytes() if ref=='self' else git(ref,path)
        if edit:data=data.replace(b'import Patchelf.CLI.Flags',b'import Patchelf.Elf.Reader')
        (out/stem(n,'.lean')).write_bytes(data)
    changed=set(routes)
    while (more:={n for n,r in g.items() if set(r['direct'])&changed})-changed:changed|=more
    while changed:
        n=next(n for n in sorted(changed) if not set(g[n]['direct'])&changed)
        check(resolved(n,'.lean'),g[n]['source'])
        for i,h in g[n]['direct'].items():check(resolved(i,'.olean'),h)
        if n not in routes:(out/stem(n,'.lean')).write_bytes(resolved(n,'.lean').read_bytes())
        subprocess.run([sdk/'bin/lean','-DwarningAsError=true','-o',stem(n,'.olean'),stem(n,'.lean')],cwd=out,env=env,check=True)
        check(out/stem(n,'.olean'),g[n]['olean']);changed.remove(n)
    for n,r in g.items():
        check(resolved(n,'.lean'),r['source']);check(resolved(n,'.olean'),r['olean'])
        for i,h in r['direct'].items():check(resolved(i,'.olean'),h)
    for top in ['EraseRoots','EraseCases']:
        subprocess.run([sdk/'bin/leanchecker',top],cwd=out,env=env,check=True)
    if a.cases:
        import struct
        prep=repo/packet
        inputs=repo/(packet.rsplit('/original-command',1)[0])/'fixture-inputs/recover.py'
        subprocess.run([sys.executable,inputs,out/'originals'],check=True)
        fixtures=out/'fixtures';fixtures.mkdir()
        script=repo/(archive.rsplit('/',1)[0])/'count-reference/fixtures.py'
        subprocess.run([sys.executable,script,fixtures,repo],check=True)
        data=bytearray((fixtures/'count').read_bytes()); tab=struct.unpack_from('<Q',data,40)[0]
        struct.pack_into('<I',data,tab+2*64+40,65534);(fixtures/'missing').write_bytes(data)
        cases=['originals/cli-cached','originals/lib-cached','fixtures/count','fixtures/flagged','fixtures/wrong-kind','fixtures/missing']
        result=subprocess.check_output([sdk/'bin/lean','--run','EraseCases.lean',*cases],cwd=out,env=env)
        assert result==(here/'full-cases.log').read_bytes()
        sys.stdout.buffer.write(result)
    print('Verified',len(g),'modules and',sum(len(r['direct']) for r in g.values()),'direct bindings.')
