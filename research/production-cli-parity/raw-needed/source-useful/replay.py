"""Fresh seven-module source proof replay against an explicit production closure."""
import argparse, hashlib, json, os, shutil, subprocess, tarfile
from pathlib import Path

p = argparse.ArgumentParser()
for key in ('production', 'sdk', 'shared-archive', 'arm', 's390x', 'upstream', 'out'):
    p.add_argument('--'+key, required=True, type=Path)
a = p.parse_args()
a.out.mkdir()
here = Path(__file__).resolve().parent
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
expected = json.loads((here/'sources.json').read_text())
modules = ['Patchelf/Elf/ClassViewFrame', 'Patchelf/Elf/ClassDynamicReadback',
           'NoteMemoryView', 'MappedElection', 'SonameProjection', 'NeededAction', 'RemovalAction']
# Copy the whole consistent production root: partial Patchelf roots can shadow imports.
shutil.copytree(a.production/'.lake/build/lib/lean', a.out/'imports')
imports = (a.out/'imports').resolve()
for archive in (a.shared_archive, here/'sources.tar.gz'):
    with tarfile.open(archive) as t:
        for member in t.getmembers():
            name = member.name.removeprefix('./')
            if name in expected:
                dest = imports/name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(t.extractfile(member).read())
for name, digest in expected.items():
    assert sha(imports/name) == digest, name
lean = a.sdk/'bin/lean'
assert sha(lean) == 'e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b'
env = dict(os.environ, LEAN_PATH=str(imports))
with (a.out/'build.log').open('wb') as log:
    for module in modules:
        subprocess.run([lean, '-DwarningAsError=true', '-DmaxHeartbeats=200000',
                        '-o', imports/(module+'.olean'), imports/(module+'.lean')],
                       cwd=imports, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
fixtures = []
for arch in ('arm','s390x'):
    dest = a.out/(arch+'-prepared.so')
    subprocess.run([a.upstream,b'--add-needed',b'lib\xff.so',b'--add-needed',
                    b'lib\xef\xbf\xbd.so',b'--output',dest,getattr(a,arch)],check=True,capture_output=True)
    fixtures.append(dest)
counts = {}
for module, count, prefix in [('Qualify',6,'QUALIFIED '),('QualifyRemoval',4,'QUALIFIED-REMOVE '),('QualifyNoop',6,'QUALIFIED-NOOP ')]:
    proc = subprocess.run([lean,'--run',imports/(module+'.lean'),*fixtures],cwd=imports,env=env,check=True,capture_output=True)
    (a.out/(module+'.log')).write_bytes(proc.stdout+proc.stderr)
    assert sum(line.startswith(prefix) for line in proc.stdout.decode().splitlines()) == count
    counts[module] = count
(a.out/'report.json').write_text(json.dumps({'counts':counts,'source_hashes':expected,
    'inputs':{str(getattr(a,k)):sha(getattr(a,k)) for k in ('arm','s390x')},
    'production_commit':subprocess.check_output(['git','-C',a.production,'rev-parse','HEAD'],text=True).strip(),
    'production_sources':{str(f.relative_to(a.production)):sha(f) for f in sorted((a.production/'Patchelf').rglob('*.lean'))},
    'upstream_sha256':sha(a.upstream),'lean_sha256':sha(lean)},indent=2)+'\n')
print(json.dumps(counts))
