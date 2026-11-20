import ast,os,re,json,subprocess,sys
from pathlib import Path
w=Path(sys.argv[1]);records=json.loads(Path(__file__).with_name('sources.json').read_text())
def run(shape,target,label):
 d=target.parent;ex=target if shape=='cli' else Path(records['cli']['path']);env=os.environ.copy()
 for k in ('LD_LIBRARY_PATH','LD_AUDIT','LD_PRELOAD','NIX_PATH','NIX_REMOTE','NIX_CONFIG','NIX_USER_CONF_FILES','NIX_CONF_DIR'):env.pop(k,None)
 env.update(HOME=str(d),LD_DEBUG='libs',NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR=str(d/'no-nix-config'));target.chmod(0o755)
 if shape=='lib':env['LD_PRELOAD']=str(target)
 r=subprocess.run([ex,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json'],env=env,capture_output=True)
 dep=Path(records[shape]['provider']);loaded=[p.strip() for p in re.findall(r'calling init: ([^\n]+)',r.stderr.decode(errors='replace')) if p.strip().endswith('/'+dep.name)]
 scan=subprocess.run([sys.argv[2],target,dep.parts[3]],capture_output=True,text=True)
 assert scan.returncode==0
 return [label,r.returncode,r.stdout.decode(),loaded,scan.stdout.strip()]
if __name__=='__main__':
 for shape,x in records.items():
  out=w/shape/Path(x['path']).name;res=run(shape,out,'direct');print(shape,res);(w/shape/'client.json').write_text(json.dumps(res))
