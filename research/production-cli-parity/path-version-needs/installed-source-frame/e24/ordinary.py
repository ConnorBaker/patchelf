import json,sys,os,pathlib,subprocess,hashlib,concurrent.futures,re
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
report=json.load(open(sys.argv[1])); inputs=json.load(open('inputs.json')); tool=pathlib.Path(sys.argv[2])
def run(k):
 s=report['sources'][k];src=pathlib.Path(s['path']);request=inputs[k]['requests']['last-dir']['suffix'];out=pathlib.Path(k+'-ordinary').resolve()
 proc=subprocess.run([tool,'--set-rpath',request,'--output',out,src],capture_output=True,timeout=180)
 row=dict(source=sha(src),tool=sha(tool),editorExit=proc.returncode,error=proc.stderr.decode())
 if proc.returncode:return k,row
 out.chmod(0o755);row['published']=sha(out);row['path']=subprocess.check_output([tool,'--print-rpath',out],text=True).strip()
 env=dict(os.environ,NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR='/nonexistent',LD_LIBRARY_PATH=s['declared']['path'])
 for key in ('LD_PRELOAD','LD_AUDIT','NIX_REMOTE','NIX_CONFIG'):env.pop(key,None)
 if k=='lib':env['LD_PRELOAD']=str(out)
 exe=out if k=='cli' else report['sources']['cli']['path']; args=[str(exe),'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json']
 q=subprocess.run(args,env=env,capture_output=True);row['controlledClient']=[q.returncode,q.stdout.decode()]
 env.pop('LD_LIBRARY_PATH');q=subprocess.run(args,env=env,capture_output=True);row['standalone']=[q.returncode,q.stdout.decode(),q.stderr.decode()[:200]]
 return k,row
with concurrent.futures.ThreadPoolExecutor(2) as pool:
 print(json.dumps(dict(pool.map(run,['cli','lib'])),indent=2))
