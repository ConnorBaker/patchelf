"""Verify the original frozen Lean source and all recorded project/Cli compiler facets."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,subprocess,sys
root=Path(sys.argv[1]).resolve();buildlog=Path(sys.argv[2])
pin=sys.argv[3] if len(sys.argv)>3 else '091820adeda7f4e1a5459ed698f1f4784e39a041'
git=lambda *opts:subprocess.check_output(['git','-C',root,*opts])
sha=lambda p:sha256(p.read_bytes()).hexdigest()
names=git('ls-tree','-r','--name-only',pin,'--','../lean').decode().splitlines()
# git returns project-relative names for git ls-tree in a subdirectory.
files=[p.removeprefix('lean/') for p in names if p.endswith(('.lean','.c')) or p.endswith(('lean-toolchain','lake-manifest.json'))]
assert files and all((root/n).read_bytes()==git('show',pin+':lean/'+n) for n in files)
allbindings=[];mods=[]
for p in sorted((root/'.lake/build/ir').rglob('*.setup.json')):
    s=json.loads(p.read_text());mod=s['name'];mods.append(mod)
    for dep,paths in sorted(s['importArts'].items()):
        for path in map(Path,paths):
            base=root/('.lake/packages/Cli/.lake/build/lib/lean' if dep.startswith('Cli.') else '.lake/build/lib/lean')
            assert path==base.joinpath(*dep.split('.')[:-1],path.name) and path.exists()
            allbindings.append([mod,dep,path.name,sha(path)])
complete=buildlog.read_text()
jobs=int(sys.argv[4]) if len(sys.argv)>4 else 174
assert f'Build completed successfully ({jobs} jobs)' in complete
assert all('Built '+m+' (' in complete for m in mods)
bin=root/'.lake/build/bin/patchelf'
print(json.dumps(dict(source=pin,inputs=len(files),modules=len(mods),bindings=len(allbindings),
    bindingSha256=sha256(json.dumps(allbindings,sort_keys=True).encode()).hexdigest(),executableSha256=sha(bin),buildJobs=jobs),indent=2))
