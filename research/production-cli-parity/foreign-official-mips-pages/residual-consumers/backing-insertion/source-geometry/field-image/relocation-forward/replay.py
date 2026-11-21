"""Replay against a leased/coherently replayed field-image prefix; no native build.
The optional cold entry executes the exact pinned parent's auto-cleaning replay
and inserts only this proof callback while its verified prefix remains alive.
"""
import argparse,gzip,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
repo=next(p for p in P.parents if (p/'.git').exists()) if any((p/'.git').exists()for p in P.parents) else Path(os.environ.get('PATCHELF_REPLAY_REPO','/nonexistent'))
a=argparse.ArgumentParser();a.add_argument('--sdk',type=Path,required=True);a.add_argument('--prepared',type=Path);a.add_argument('--base',type=Path);a.add_argument('--comparison',action='store_true');args=a.parse_args()
sdk=args.sdk.resolve()/'bin';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def blob(rev,path):return subprocess.check_output(['git','-C',str(repo),'show',rev+':'+path])
if not args.prepared:
 if not args.base:a.error('--base exact original678 prefix required for cold replay; or use --prepared with its coherent LEAN_PATH')
 parent='54d9feeae8cf00203810a2b38f60bb3a05eb5a51';q='research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image'
 with tempfile.TemporaryDirectory(prefix='mips-reloc-cold-')as td:
  t=Path(td);paths=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',parent,'--',q],text=True).splitlines()
  # Includes the parent's small proof packet and its one adjacent Scrub source.
  for path in paths:
   f=t/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(blob(parent,path))
  scrub=t/Path(q).parent/'Scrub.lean';scrub.write_bytes(blob(parent,str(Path(q).parent/'Scrub.lean')))
  for rel in ['path-insertion/ordered/Ordered.lean','path-insertion/PoolRead.lean','path-insertion/source-stage/SourceStage.lean','path-insertion/Insertion.lean','mips-runtime-debug/source-compaction-rows/MipsRowScan.lean']:
   path='research/production-cli-parity/'+rel;f=t/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(blob(parent,path))
  path=str(Path(q).parent/'Splice.lean');f=t/path;f.write_bytes(blob(parent,path))
  driver=t/q/'replay.py';text=driver.read_text()
  text=text.replace('repo = next(d for d in packet.parents if (d / ".git").exists())','repo = Path('+repr(str(repo))+')')
  hook='    run(sys.executable, '+repr(str(Path(__file__).resolve()))+', "--sdk", '+repr(str(args.sdk.resolve()))+', "--prepared", str(d)'+(', "--comparison"'if args.comparison else '')+')\n'
  text=text.replace('print("Replayed 2 source witnesses',hook+'print("Replayed 2 source witnesses')
  driver.write_text(text)
  subprocess.run([sys.executable,str(driver),'--sdk',str(args.sdk.resolve()),'--base',str(args.base.resolve()),'--reelection'],check=True)
 sys.exit(0)
with tempfile.TemporaryDirectory(prefix='mips-reloc-proof-')as td:
 d=Path(td);lib=d/'lib';lib.mkdir();prepared=args.prepared.resolve()
 env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'])
 inherited=env.get('LEAN_PATH',os.pathsep.join(map(str,[prepared/'election',prepared/'impl',prepared/'base',prepared])))
 env['LEAN_PATH']=os.pathsep.join([str(lib),str(prepared),str(prepared/'lib'),inherited])
 def run(*cmd,**kw):return subprocess.run(list(map(str,cmd)),cwd=d,env=env,check=True,**kw)
 reused=json.loads((P/'reuse.json').read_text())
 for n,path in reused['sources'].items():
  b=blob(reused['commit'],path)
  if n in reused['importRewrite']:
   x,y=reused['importRewrite'][n];b=b.replace(x.encode(),y.encode())
  f=d/(n+'.lean');f.write_bytes(b);assert sha(f)==reused['sha256'][n]
 for f in (P/'source').glob('*.lean'):(d/f.name).write_bytes(f.read_bytes())
 names=['Relocations','ShiftedRelocations','RuntimeElection','SoleForward','SoleRetained','Windows','SoleProfileControl']
 if args.comparison:
  for f in (P/'comparison').glob('*.lean'):(d/f.name).write_bytes(f.read_bytes())
  names+=['ProgramBacking','BackingQuery','Forward','FreshForward','Retained','ProfileControl']
 for n in names:run(sdk/'lean','--root',d,'-DwarningAsError=true','-o',lib/(n+'.olean'),d/(n+'.lean'))
 run(sdk/'leanchecker','SoleRetained')
 f=d/'libfoo.original';f.write_bytes(gzip.decompress(blob('471decca','research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/libfoo.gz')))
 for n,log in [('SoleCases','sole-cases.log')]+([('Cases','cases-final.log')]if args.comparison else[]):
  result=run(sdk/'lean','--root',d,'-DwarningAsError=true','--run',d/(n+'.lean'),f,capture_output=True,text=True)
  assert result.stdout==(P/log).read_text(),(n,result.stdout)
 print('PASS: nonempty source-qualified relocation guard, advances0/65536, changed-REL negatives; temporary proof subset retired')
