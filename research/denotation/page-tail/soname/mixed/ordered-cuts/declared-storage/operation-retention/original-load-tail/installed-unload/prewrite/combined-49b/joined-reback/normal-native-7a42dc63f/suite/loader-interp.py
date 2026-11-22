from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
xs=load(o/'rpath.json.gz')['files'];src=Path(xs[14]['path']);bash=Path(xs[2]['path']);w=d/'loader'
def run(a):return sp.run(a,capture_output=True,timeout=12,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')})
g={}
for role,file in [('original',src),('forced',w/'candidate'),('cpp',w/'upstream')]:
 target=w/('bash-'+role);pr=run([kit.REFERENCE,'--set-interpreter',file,'--output',target,bash]);assert pr.returncode==0;target.chmod(0o755);assert sp.check_output([kit.REFERENCE,'--print-interpreter',target],text=True).strip()==str(file)
 x=run([target,'--noprofile','--norc','-c','printf "BASH %s\\n" "$BASH_VERSION"; exit 43']);g[role]=dict(editorSHA=suite.digest(file),sourceSHA=suite.digest(bash),targetSHA=suite.digest(target),exit=x.returncode,stdout=x.stdout.decode(),stderr=x.stderr.decode())
put('kernel-interpreter.json',g);print({k:(v['exit'],v['stdout'],v['stderr']) for k,v in g.items()})
