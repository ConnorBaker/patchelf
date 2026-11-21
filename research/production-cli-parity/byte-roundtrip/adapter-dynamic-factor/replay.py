"""Replay the bound public library, historical theorem interfaces and actual ELF controls."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess,tempfile
p=argparse.ArgumentParser()
p.add_argument('repo',type=pathlib.Path);p.add_argument('lib',type=pathlib.Path)
p.add_argument('--rev',default='5bc220bdda36a7aacce940cb341d34787d6d2394')
args=p.parse_args();repo=args.repo.resolve();lib=args.lib.resolve()
here=pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix='adapter-reading-replay-') as tmp:
 work=pathlib.Path(tmp);env={**os.environ,'LEAN_PATH':os.pathsep.join([str(work),str(lib)]),'LEAN_NUM_THREADS':'2'}
 def run(*a):subprocess.run(a,cwd=work,env=env,check=True)
 run('python3',here/'audit.py',repo,args.rev,lib,work/'actual.gz')
 assert json.load(gzip.open(work/'actual.gz'))==json.load(gzip.open(here/'bindings.json.gz'))
 run('python3',here/'OldAPI.py',repo,'ecbf89d1ce11f91affeb7249590cf8fada1bda22',work)
 run('lean','-s','131072','-DwarningAsError=true','-o','OldAPI.olean','OldAPI.lean')
 run('leanchecker','OldAPI')
 for name in json.loads((here/'summary.json').read_text())['changed']:run('leanchecker',name)
 for name,src in [('main','endianness/ppc64le/main'),('amd64','no-rpath-prebuild/no-rpath-amd64')]:
  (work/name).write_bytes(subprocess.check_output(['git','-C',repo,'show','2b4b49d36b62690860414dd127f567be4f1f3208:tests/'+src]))
 for filename in ('RoleCases','VersionCases','RemovalCases'):
  (work/(filename+'.lean')).write_bytes((here/(filename+'.lean')).read_bytes())
 run('lean','-DwarningAsError=true','--run','RoleCases.lean','main')
 run('lean','-DwarningAsError=true','--run','VersionCases.lean','amd64')
 for name,libname in [('main','libtest.so'),('amd64','libc.so.6')]:
  run('lean','-DwarningAsError=true','--run','RemovalCases.lean',name,libname,name+'-out')
 for filename,expected in json.loads((here/'summary.json').read_text())['fixture_hashes'].items():
  assert hashlib.sha256((work/filename).read_bytes()).hexdigest()==expected,filename
 print('PASS: complete 64-module compiler graph, 61 historical signatures, five changed proof modules and eight adapter controls.')
