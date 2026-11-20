"""Run current production and official C on the unchanged accepted alias source."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile
source,production,upstream,out=map(lambda x:Path(x).resolve(),sys.argv[1:])
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(source)=='ca9b2074f072bb9e2bbeef6077e4a880c213b0fa4e1a16bcfaae943d1f420a53'
env={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL') if k in os.environ}
rows={}
for which,tool in [('production',production),('upstream',upstream)]:
    p=Path(tempfile.mkdtemp(prefix=which+' ',dir=out))/'apt'
    p.write_bytes(source.read_bytes())
    p.chmod(0o755)
    cmd=lambda args:subprocess.run(args,env=env,capture_output=True,text=True,check=True,timeout=120).stdout.strip()
    cmd([tool,'--set-rpath','$ORIGIN/lib',p])
    path=cmd([tool,'--print-rpath',p])
    native=cmd([p,'--version'])
    assert path=='$ORIGIN/lib' and native=='apt 2.8.4 (arm64)'
    row=next(l.strip() for l in cmd(['readelf','-VW',p]).splitlines() if 'Name:' in l and l.endswith('Version: 7'))
    assert 'Name: GLIBC_2.34 ' in row
    rows[which]=dict(tool=digest(tool),target=digest(p),native=native,requirement=row,runpath=path)
print(json.dumps(rows,indent=2))
