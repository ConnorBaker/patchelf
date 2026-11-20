"""Measure package path edits on an installed Nix executable and its libnixstore."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ['wrapper','nix','lib','provider','old','new','cpp','out']:p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args(); out=a.out.resolve();out.mkdir()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
    x=subprocess.check_output(['readelf','-Wd',p],text=True)
    pth,=re.findall(r'\((RUNPATH|RPATH)\).*?\[(.*?)\]',x)
    return {'mode':pth[0],'path':pth[1],'needed':re.findall(r'\(NEEDED\).*?\[(.*?)\]',x)}
def host(exe,lib,provider,directory,expected=None):
    env=dict(os.environ)
    for key in ['LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT','NIX_CONFIG','NIX_REMOTE','NIX_PATH','NIX_USER_CONF_FILES','NIX_CONF_DIR']:
        env.pop(key,None)
    env.update(LD_DEBUG='libs',HOME=str(directory),XDG_CACHE_HOME=str(directory/'cache'),XDG_STATE_HOME=str(directory/'state'),NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR=str(directory/'no-nix-conf'))
    if lib is not None: env['LD_PRELOAD']=str(lib)
    proc=subprocess.run([exe,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json'],env=env,capture_output=True,timeout=90)
    text=proc.stderr.decode(errors='backslashreplace')
    names=['libnixstore.so.2.36.0','libseccomp.so.2']
    init=re.findall(r'calling init: ([^\n]+)',text)
    selected=[s.strip() for s in init if any(s.strip().endswith('/'+n) for n in names)]
    return dict(exit=proc.returncode,stdout=proc.stdout.decode(),loaded=selected,
                provider_realpath=[str(Path(s).resolve()) for s in selected],via_origin=any(Path(s)==expected for s in selected) if expected else None,
                error_tail=text[-1000:] if proc.returncode else '')
def edit(target,src,tool,label,kind,request,old,provider):
    d=out/(target+'-'+label+'-'+kind);d.mkdir()
    home=d/'home';home.mkdir()
    aliases=d/'providers';aliases.mkdir();(aliases/provider.name).symlink_to(provider)
    dest=d/src.name
    dest.write_bytes(b'unchanged destination');dest.chmod(0o755)
    q=subprocess.run([tool,'--set-rpath',request,'--output',dest,src],capture_output=True,timeout=180)
    row={'editor':label,'editor_sha':sha(tool),'request':request,'rc':q.returncode,'stdout':q.stdout.decode(errors='backslashreplace'),'stderr':q.stderr.decode(errors='backslashreplace'),'dest_sentinel':dest.read_bytes()==b'unchanged destination'}
    if q.returncode==0:
        y=read(dest)
        result=host(dest if target=='cli' else a.nix, dest if target=='lib' else None,provider,home,aliases/provider.name)
        row.update(sha256=sha(dest),kind='identity' if sha(src)==sha(dest) else 'changed',reopened=y,correct=y['mode']==old['mode'] and y['path']==request,retained_needed=y['needed']==old['needed'],client=result)
    print(target,label,kind,row['rc'],row.get('kind'),row.get('stderr'),row.get('client',{}).get('via_origin'),flush=True)
    (d/'result.json').write_text(json.dumps(row,indent=2)+'\n')
    return target+'-'+label+'-'+kind,row
assert str(a.nix) in a.wrapper.read_text()
targets=[('cli',a.nix,a.lib),('lib',a.lib,a.provider)]
sources={}
jobs=[]
for target,store,provider in targets:
    orig=out/('original-'+target);orig.mkdir()
    src=orig/store.name;shutil.copy2(store,src);before=sha(src);assert before==sha(store)
    old=read(src);assert provider.name in old['needed']
    dirs=old['path'].split(':')
    assert str(provider.parent) in dirs
    replacement=':'.join('$ORIGIN/providers' if d==str(provider.parent) else d for d in dirs)
    assert replacement!=old['path'] and len(replacement)<len(old['path'])
    growth='$ORIGIN/providers:'+old['path']
    home=orig/'home';home.mkdir()
    original_run=host(src if target=='cli' else a.nix,src if target=='lib' else None,provider,home)
    assert original_run['exit']==0 and json.loads(original_run['stdout'])=={'trusted':True,'url':'dummy://'}
    sources[target]=dict(path=str(store),sha256=before,size=store.stat().st_size,declared=old,provider=str(provider),provider_sha=sha(provider),original_run=original_run)
    for label,tool in [('cpp',a.cpp),('1c9bcc72',a.old),('c49d2ae8',a.new)]:
        for kind,request in [('fitting',replacement),('growing',growth),('existing',old['path'])]:
            jobs.append((target,src,tool,label,kind,request,old,provider))
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    results=dict(pool.map(lambda job:edit(*job),jobs))
for target,store,_ in targets:assert sha(store)==sha(out/('original-'+target)/store.name)==sources[target]['sha256']
(out/'report.json').write_text(json.dumps(dict(wrapper=str(a.wrapper),wrapper_sha=sha(a.wrapper),sources=sources,results=results),indent=2)+'\n')
