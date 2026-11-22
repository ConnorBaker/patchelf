"""Rebuild just the transitive users of the changed physical acquisition."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp

HERE=Path(__file__).resolve().parent
def closure(g,names):
    order=[];seen=set()
    def go(n):
        if n in seen:return
        seen.add(n)
        for k in g[n]['direct']:go(k)
        order.append(n)
    for n in names:go(n)
    return order

def bind(parent,new,sdk,graph,version):
    roots=closure(graph,['Patchelf.Main','FileResult'])
    assert len(roots)==216
    modified={n for n in roots if 'Patchelf.Elf.MappedPathSet' in closure(graph,[n])}
    assert len(modified)==63
    (new.parent/'version').write_bytes(version)
    def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
    for n in roots:
        row=graph[n];path=Path(n.replace('.','/')+'.lean');src=parent/path;dest=new/path
        dest.parent.mkdir(parents=True,exist_ok=True)
        assert digest(src)==row['source'],n
        for ext,h in row['facets'].items():assert digest(src.with_suffix(ext))==h,(n,ext)
        if n in modified:shutil.copyfile(src,dest)
        else:
            for ext in ['.lean','.ir','.olean','.olean.private','.olean.server']:
                original=src.with_suffix(ext)
                if original.is_file():
                    try:os.link(original,dest.with_suffix(ext))
                    except OSError:shutil.copyfile(original,dest.with_suffix(ext))
    sp.run(['patch','--silent','-p1','-i',HERE/'terminal.patch'],cwd=new,check=True)
    env=os.environ|{'LEAN_PATH':str(new),'PATH':str(sdk)+':'+os.environ['PATH']}
    # The two historic parent records bind only their source and public interface.
    # Recreate their implementation facets before importing them in a changed proof.
    check=new.parent/'implementation';check.mkdir()
    for n in ['IndexByte','OSPathFrame']:
        f=Path(n+'.lean');shutil.copyfile(new/f,check/f)
        sp.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',f.with_suffix('.olean'),f],
               cwd=check,env=env|{'LEAN_PATH':str(check)+':'+str(new)},check=True)
        for ext in ['.olean','.ir','.olean.private','.olean.server']:
            assert digest(check/f.with_suffix(ext))==digest(new/f.with_suffix(ext)),(n,ext)
    for n in roots:
        if n not in modified:continue
        path=Path(n.replace('.','/')+'.lean')
        sp.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',path.with_suffix('.olean'),path],cwd=new,env=env,check=True,stdout=sp.DEVNULL)
    actual={}
    for n in modified:
        f=(new/n.replace('.','/')).with_suffix('.lean')
        paths=sp.check_output([sdk/'lean','--deps',f],cwd=new,env=env,text=True).splitlines()
        direct=sorted({'.'.join(Path(k).relative_to(new).with_suffix('').parts) for k in paths if Path(k).is_relative_to(new)})
        assert direct==sorted(graph[n]['direct']),n
        actual[n]={'source':digest(f),'physical':len(f.read_bytes().splitlines()),'direct':direct,'facets':{ext:digest(f.with_suffix(ext)) for ext in ['.ir','.olean','.olean.private','.olean.server'] if f.with_suffix(ext).is_file()}}
    return actual
