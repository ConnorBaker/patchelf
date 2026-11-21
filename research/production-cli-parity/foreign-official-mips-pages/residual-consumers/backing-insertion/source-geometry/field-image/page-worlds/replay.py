"""Proof-only replay; --prepared borrows a coherent field-image prefix.
--base runs the pinned auto-cleaning field-image source replay, then this leaf.
No native compiler or guest is invoked.
"""
import argparse,gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
repo=next((p for p in P.parents if (p/'.git').exists()),Path(os.environ.get('PATCHELF_REPLAY_REPO','/nonexistent')))
a=argparse.ArgumentParser();a.add_argument('--sdk',type=Path,required=True);a.add_argument('--prepared',type=Path);a.add_argument('--base',type=Path);args=a.parse_args()
sdk=args.sdk.resolve()/'bin';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def blob(rev,path):return subprocess.check_output(['git','-C',str(repo),'show',rev+':'+path])
q='research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image'
if not args.prepared:
 if not args.base:a.error('provide --base exact 678 lower prefix or --prepared coherent field-image tier')
 parent='54d9feeae8cf00203810a2b38f60bb3a05eb5a51'
 with tempfile.TemporaryDirectory(prefix='mips-world-cold-')as td:
  t=Path(td)
  for path in subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',parent,'--',q],text=True).splitlines():
   f=t/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(blob(parent,path))
  for rel in [str(Path(q).parent/'Scrub.lean'),str(Path(q).parent/'Splice.lean')]+['research/production-cli-parity/'+x for x in ['path-insertion/ordered/Ordered.lean','path-insertion/PoolRead.lean','path-insertion/source-stage/SourceStage.lean','path-insertion/Insertion.lean','mips-runtime-debug/source-compaction-rows/MipsRowScan.lean']]:
   f=t/rel;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(blob(parent,rel))
  driver=t/q/'replay.py';text=driver.read_text().replace('repo = next(d for d in packet.parents if (d / ".git").exists())','repo = Path('+repr(str(repo))+')')
  hook='    run(sys.executable, '+repr(str(P/'replay.py'))+', "--sdk", '+repr(str(args.sdk.resolve()))+', "--prepared", str(d))\n'
  text=text.replace('print("Replayed 2 source witnesses',hook+'print("Replayed 2 source witnesses');driver.write_text(text)
  subprocess.run([sys.executable,str(driver),'--sdk',str(args.sdk.resolve()),'--base',str(args.base.resolve()),'--reelection'],check=True)
 sys.exit(0)
with tempfile.TemporaryDirectory(prefix='mips-world-proof-')as td:
 d=Path(td);prepared=args.prepared.resolve();lib=d/'lib';lib.mkdir()
 inherited=os.environ.get('LEAN_PATH',os.pathsep.join(map(str,[prepared/'election',prepared,prepared/'impl',prepared/'base'])))
 env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib)+':'+inherited)
 def run(*cmd,**kw):return subprocess.run(list(map(str,cmd)),cwd=d,env=env,check=True,**kw)
 canonical=q+'/relocation-forward/source/RuntimeElection.lean'
 (d/'RuntimeElection.lean').write_bytes(blob('f6078cc51e63d6708746ed80eef8ce86fa8d1f93',canonical))
 for f in (P/'source').glob('*.lean'):(d/f.name).write_bytes(f.read_bytes())
 for n in ['RuntimeElection','Worlds','WorldRole','RoleRead','WorldMeaning','PathRefs','PathRoles','WorldCases','Shadow']:
  run(sdk/'lean','--root',d,'-DwarningAsError=true','-o',lib/(n+'.olean'),d/(n+'.lean'))
 run(sdk/'leanchecker','PathRoles')
 occupied=gzip.decompress(blob('73ea49ca','research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz'))
 results={}
 for name in ['free','occupied']:
  f=d/(name+'.elf');f.write_bytes(occupied[:2008]+bytes([int(name=='occupied')])+occupied[2009:])
  out=run(sdk/'lean','--root',d,'-DwarningAsError=true','--run',d/'WorldCases.lean',f,capture_output=True,text=True)
  results[name]={'inputSHA256':sha(f),'stdout':out.stdout}
 b=bytearray((d/'free.elf').read_bytes());struct.pack_into('<8I',b,52+10*32,1,0x1f00,0x400f00,0x400f00,1,1,5,4096);b[4096:8192]=b[:4096]
 for name,changed in [('shadow-equal',False),('shadow-changed',True)]:
  c=bytearray(b)
  if changed:struct.pack_into('<I',c,4636+4,162)
  f=d/(name+'.elf');f.write_bytes(c)
  out=run(sdk/'lean','--root',d,'-DwarningAsError=true','--run',d/'Shadow.lean',f,'changed'if changed else'equal',capture_output=True,text=True)
  results[name]={'inputSHA256':sha(f),'stdout':out.stdout}
 assert results==json.loads((P/'results.json').read_text()),results
 print('PASS: all five pages/two origins and actual retainMipsRoles from source resources at advances0/65536; nominal-vs-rounded counterexample; scratch retired')
