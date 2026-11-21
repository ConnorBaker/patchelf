"""Original-only role readback proof: four package files and six discriminators."""
import argparse,hashlib,os,subprocess,tempfile,shutil
from pathlib import Path
from replay import prepare
parser=argparse.ArgumentParser(description=__doc__)
for s in ['sdk','library','cli-library','fixtures']:parser.add_argument('--'+s,required=True,type=Path)
args=parser.parse_args();here=Path(__file__).resolve().parent;sdk=args.sdk.resolve()/'bin'
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp); env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,[d,args.library.resolve(),args.cli_library.resolve()])))
 def run(*cmd):return subprocess.check_output(cmd,cwd=d,env=env,text=True)
 for mod in ['Frame','MipsRowScan','TableMode','OriginalTables']:
  shutil.copyfile(here/(mod+'.lean'),d/(mod+'.lean'));run(sdk/'lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
 run(sdk/'leanchecker','OriginalTables')
 src=(args.fixtures/'free.elf').read_bytes()
 paths=[]
 for kind in ['cache','split-different','split-order','two-active','watch-high','watch-low']:
  p=d/kind;p.write_bytes(prepare(src,kind));paths.append(p)
 names=['free.elf','occupied.elf','provider.elf.occupied','provider.elf.prepared']
 result=run(sdk/'lean','--run',d/'OriginalTables.lean',*(args.fixtures.resolve()/n for n in names),*paths)
 assert result==(here/'tables.log').read_text()
 print(result,end='')
