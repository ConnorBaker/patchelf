from pathlib import Path
import subprocess,sys,json,os,hashlib,re
root,report=map(Path,sys.argv[1:3]); sources=json.loads(report.read_text())['sources']
rs={}
for k in ['cli','lib']:
    original=Path(sources[k]['path']); result=root/k
    info=lambda f:subprocess.check_output(['readelf','--wide','--dynamic',f],text=True)
    rp=lambda s: re.search(r'\((RUNPATH|RPATH)\).*?\[([^\]]*)\]',s).group(2)
    needed=lambda s:re.findall(r'\(NEEDED\).*?\[([^\]]*)\]',s)
    orig=info(original); dst=info(result);old=rp(orig); new=rp(dst)
    assert new==old.split(':')[-1] and needed(orig)==needed(dst)
    env=dict(os.environ,NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR='/nonexistent')
    for v in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH','NIX_REMOTE','NIX_CONFIG']:env.pop(v,None)
    if k=='lib':env['LD_PRELOAD']=str(result)
    args=[str(result if k=='cli' else Path(sources['cli']['path'])),'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json']
    clients=[]
    for mode in ['independent','original provider directories']:
        if mode.startswith('original'):env['LD_LIBRARY_PATH']=old
        r=subprocess.run(args,env=env,capture_output=True,timeout=90)
        clients.append([mode,r.returncode,r.stdout.decode(),r.stderr.decode().replace(str(root),'WORK')[:350]])
    assert clients[1][1]==0 and 'dummy://' in clients[1][2]
    rs[k]=dict(original=hashlib.sha256(original.read_bytes()).hexdigest(),emitted=hashlib.sha256(result.read_bytes()).hexdigest(),old_path_remaining=old.encode() in result.read_bytes(),targetPath=new,clients=clients)
(root/'client.json').write_text(json.dumps(rs,indent=2)+'\n')
