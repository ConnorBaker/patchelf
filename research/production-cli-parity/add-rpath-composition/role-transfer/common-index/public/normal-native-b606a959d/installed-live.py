from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
w=d/'installed';xs=load(o/'installed.json.gz');base=load(prev/'installed.json.gz')['files'];libc=Path(base[14]['path']);env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
api={6:('GC_get_version','int'),15:('curl_version','str'),17:('sqlite3_libversion_number','int'),23:('BZ2_bzlibVersion','str'),27:('OpenSSL_version_num','int'),28:('TLS_method','ptr'),32:('ZSTD_versionNumber','int'),37:('zlibVersion','str'),38:('sqlite3_libversion_number','int'),39:('XML_ExpatVersion','str')}
rd="""import ctypes as c,json,sys
l=c.CDLL(sys.argv[1]);f=getattr(l,sys.argv[2]);k=sys.argv[3];f.restype={'int':c.c_ulong,'ptr':c.c_void_p,'str':c.c_char_p}[k];z=f();print(json.dumps(z.decode() if k=='str' else bool(z) if k=='ptr' else z))"""
res={}
for i,(fn,typ) in api.items():
 src=Path(xs[i]['path']);prefix=[libc,'--library-path',base[i]['old_text']+':'+str(libc.parent)+':/lib/aarch64-linux-gnu:/usr/lib/aarch64-linux-gnu'] if i in (6,15,17) else [];sets={}
 # Existing RUNPATHs with $ORIGIN resolve relative to the edited file. Recreate the source's library neighbors by-link in its private relocation directory.
 p=w/('pkg-'+str(i));p.mkdir()
 for f in src.parent.iterdir():
  if '.so' in f.name and f.name!=src.name:(p/f.name).symlink_to(f)
 for name in ['source','selected','candidate']:
  if name!='source' and xs[i][name]['add']['rc']:continue
  dest=p/src.name
  if dest.exists():dest.unlink()
  inp=src if name=='source' else w/f'{i}-{name}-add'
  if name!='source':assert suite.digest(inp)==xs[i][name]['add']['sha']
  shutil.copyfile(inp,dest)
  a=sp.run([*prefix,sys.executable,'-IS','-c',rd,dest,fn,typ],capture_output=True,env=env,timeout=15)
  sets[name]=dict(exit=a.returncode,stdout=a.stdout.decode(),stderr=a.stderr.decode().replace(str(p),'$PACKAGE'))
 res[i]=sets
put('installed-loads.json.gz',res)
# Interpreter context has stronger requirements than a DSO. The ordinary request can accept an output on which glibc itself refuses to start.
m={}
for name,f in [('source',libc),('selected',w/'14-selected-add'),('candidate',w/'14-candidate-add')]:
 if name!='source' and xs[14][name]['add']['rc']:m[name]={'editRefused':True};continue
 z=w/('interp-'+name);shutil.copyfile(f,z);z.chmod(0o755);q=sp.run([z,base[2]['path'],'--noprofile','--norc','-c','printf "%s\\n" "$BASH_VERSION"; exit 43'],capture_output=True,env=env,timeout=15);m[name]=dict(exit=q.returncode,stdout=q.stdout.decode(),stderr=q.stderr.decode(),sha=suite.digest(z))
put('installed-loader.json',m)
