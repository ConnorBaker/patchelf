"""Audit a by-value Main compiler prefix against its normal baseline and precise revision."""
import gzip,hashlib,json,subprocess,sys
from pathlib import Path

def audit(root,cli,donor,prefix,checkout,sdk,rev):
    h=lambda b:hashlib.sha256(b).hexdigest()
    base=json.load(gzip.open(Path(__file__).resolve().parents[2]/'normal-native-d11194a45/main.json.gz'))
    mods=base['modules']; basebound=0; affected={'Patchelf.CLI.Flags','Patchelf.CLI.Maps','Patchelf.CLI.RenameNames','Patchelf.Main'}
    files=subprocess.check_output(['git','-C',root,'diff','--name-only',base['source'],rev]).decode().splitlines()
    added={p.removeprefix('lean/').removesuffix('.lean').replace('/','.') for p in files}-mods.keys()
    names=set(mods)|added
    assert all(m in affected|added for m in (p.removeprefix('lean/').removesuffix('.lean').replace('/','.') for p in files))
    leaves={};counts=[0,0];nEdges=0
    def blob(repo,sha,path):
        return subprocess.check_output(['git','-C',repo,'show',sha+':'+path])
    for n in sorted(names):
        idp=Path(*n.split('.')); p=str(idp)+'.lean'; core=n.startswith('Cli.')
        raw=blob(cli,base['Cli'],p) if core else blob(root,rev,'lean/'+p)
        counts[0]+=len(raw.splitlines());counts[1]+=sum(bool(line.strip()) for line in raw.splitlines())
        if n in mods:
            old=raw if core else blob(root,base['source'],'lean/'+p)
            assert h(old)==mods[n]['sourceSHA'],n
            if n!='Patchelf.Main':
                assert h((donor/p).read_bytes())==h(old)
                for ext,b in mods[n]['facets'].items():assert h((donor/(str(idp)+ext)).read_bytes())==b
            for dep,records in mods[n]['compilerBindings'].items():
                if dep in mods:
                    for nm,b in records.items():
                        ext='.'+nm.split(dep.split('.')[-1]+'.')[-1]
                        assert b==mods[dep]['facets'][ext];basebound+=1
        if n in affected|added:
            assert (checkout/p).read_bytes()==raw
            env={'LEAN_PATH':str(prefix)}
            ds=subprocess.check_output([sdk/'lean','--deps',p],cwd=checkout,env=env,text=True).splitlines()
            direct=[]
            for s in ds:
                dep=Path(s)
                if dep.is_relative_to(prefix):
                    name='.'.join(dep.relative_to(prefix).with_suffix('').parts);assert name in names;direct.append(name)
            leaves[n]={'source':h(raw),'direct':sorted(direct),'facets':{k:h((prefix/(str(idp)+k)).read_bytes()) for k in ['.olean','.olean.private','.olean.server','.ir']}}
        else:
            for ext,b in mods[n]['facets'].items():assert h((prefix/(str(idp)+ext)).read_bytes())==b
        nEdges+=len(leaves[n]['direct'] if n in leaves else mods[n]['direct'])
    return dict(revision=rev,parent=base['source'],baselineSources=len(mods),baselineBoundFacets=basebound,
                closure=dict(sources=len(names),physical=counts[0],nonblank=counts[1],directEdges=nEdges),changed=leaves)
if __name__=='__main__':
    paths=list(map(lambda p:Path(p).resolve(),sys.argv[1:-1]))
    print(json.dumps(audit(*paths,sys.argv[-1]),indent=2,sort_keys=True))
