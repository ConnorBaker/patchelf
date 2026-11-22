from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
xs=load(o/'installed.json.gz');src=Path(xs[14]['path']);bash=Path(xs[2]['path']);arg=xs[14]['component'];env={k:v for k,v in os.environ.items() if not k.startswith('LD_')};rec={}
for label,editor in [('source',None),('upstream',kit.REFERENCE),('selected',selected),('candidate',ed)]:
 f=d/('loader-'+label)
 if editor:sp.run([editor,'--add-rpath',arg,'--output',f,src],check=True);assert suite.digest(f)==xs[14][label]['add']['sha']
 else:shutil.copyfile(src,f)
 f.chmod(0o755)
 x={}
 for key,argv in [('bash',[f,bash,'--noprofile','--norc','-c','echo "$BASH_VERSION";exit 43']),('version',[f,'--version']),('list',[f,'--list',bash])]:
  q=sp.run(argv,capture_output=True,env=env,timeout=9);x[key]=[q.returncode,q.stdout.decode(),q.stderr.decode()]
 rec[label]={'sha':suite.digest(f),'tests':x}
put('installed-loader-all.json.gz',rec)
