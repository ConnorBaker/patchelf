"""One automatically removed source subset; no native build or guest."""
import argparse,gzip,hashlib,json,os,struct,subprocess,tempfile,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);p.add_argument('--sdk-bin',required=True,type=Path);p.add_argument('--lib',type=Path,help='optional verifiedf400 lower; otherwise compile53 product modules');a=p.parse_args();here=Path(__file__).resolve().parent;sdk=a.sdk_bin.resolve();repo=a.repo.resolve();meta=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()));refs=json.loads((here/'source-refs.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest();g=lambda r,f:subprocess.check_output(['git','-C',repo,'show',r+':'+f]);q='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/'
with tempfile.TemporaryDirectory(prefix='mips-mode-virtual-')as tmp:
 w=Path(tmp);src=w/'src';src.mkdir();lib=w/'lib';lib.mkdir();fixture=w/'fixtures';fixture.mkdir();start=time.monotonic()
 for n,r in refs.items():
  data=g(r['commit'],r['path'])if 'commit'in r else(here/r['path']).read_bytes();assert H(data)==meta[n]['source'];f=src/(n.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data)
 base=a.lib.resolve()if a.lib else lib
 if a.lib:
  for n,r in meta.items():
   if not n.startswith('Patchelf.'):continue
   f=base/(n.replace('.','/')+'.olean');assert H(f.read_bytes())==r['olean'],n
   for dep,h in r['imports'].items():assert meta[dep]['olean']==h
 env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib)+':'+str(base));done=set()
 def compile(n):
  if n in done:return
  for d in meta[n]['imports']:compile(d)
  if not(a.lib and n.startswith('Patchelf.')):
   f=n.replace('.','/');dest=lib/(f+'.olean');dest.parent.mkdir(parents=True,exist_ok=True);subprocess.run([sdk/'lean','--root',src,'-DwarningAsError=true','-o',dest,src/(f+'.lean')],env=env,check=True)
  done.add(n)
 compile('RetainSource');subprocess.run([sdk/'leanchecker','RetainSource'],env=env,check=True)
 for n in ['fixtures.py','provider-prepared.gz','inputs.json']:(w/n).write_bytes(g('8d7683ef2f9375d7602b9f435108fb4ffeab51ae',q+n))
 subprocess.run(['python3',w/'fixtures.py',repo,fixture],check=True)
 ns={};exec(g('8d7683ef2f9375d7602b9f435108fb4ffeab51ae',q+'replay.py').decode().split('def main(t):')[0],ns)
 for name in ['cache','split-different','split-order','two-active','watch-high','watch-low']:(fixture/name).write_bytes(ns['prepare']((fixture/'free.elf').read_bytes(),name))
 b=bytearray((fixture/'free.elf').read_bytes());po=struct.unpack_from('<I',b,28)[0];pn=struct.unpack_from('<H',b,44)[0];ps=struct.unpack_from('<H',b,42)[0];loads=[i for i in range(pn)if struct.unpack_from('<I',b,po+i*ps)[0]==1];struct.pack_into('<8I',b,po+loads[-1]*ps,1,0x1800,0x400800,0x400800,8,8,4,0x1000);b[4096+po:4096+po+pn*ps]=b[po:po+pn*ps];(fixture/'shadow-different.elf').write_bytes(b);b[4096:4096+2008]=b[:2008];(fixture/'shadow-equal.elf').write_bytes(b)
 controls=json.loads((here/'controls.json').read_text())
 for n,r in controls.items():data=(fixture/n).read_bytes();assert len(data)==r['size']and H(data)==r['sha256'],n
 names=['free.elf','occupied.elf','provider.elf.prepared','provider.elf.occupied','cache','split-different','split-order','two-active','watch-high','watch-low'];driver=src/'Driver.lean';driver.write_text('import ModeCapture\n#eval ModeVirtualControl.run '+json.dumps([str(fixture/n)for n in names])+'\n');out=subprocess.check_output([sdk/'lean','--root',src,driver],env=env,text=True);assert sorted(out.splitlines())==sorted((here/'cases-final.log').read_text().splitlines());print(out,end='')
 driver.write_text((here/'ProbeBody.lean').read_text()+'\n#eval show IO Unit from do\n  for path in '+json.dumps([str(fixture/n)for n in ['shadow-different.elf','shadow-equal.elf']])+''' do
    let b ← IO.FS.readBinFile path
    IO.println s!"{System.FilePath.fileName path}: {repr (probe b)}"
''');shadow=subprocess.check_output([sdk/'lean','--root',src,driver],env=env,text=True);assert shadow==(here/'shadow.log').read_text();print(shadow,end='');print(json.dumps({'strict':'PASS','kernel':'PASS','controls':'15success/5original-refusal','wallSeconds':time.monotonic()-start,'cost':json.loads((here/'cost.json').read_text())}))

 b=bytearray((fixture/'free.elf').read_bytes());struct.pack_into('<I',b,664,struct.unpack_from('<I',b,664)[0]+1);(fixture/'debug-unwritable.elf').write_bytes(b)
 body=(here/'RetainCasesBody.lean').read_text()
 driver.write_text(body+'\n#eval retainCases '+json.dumps([str(fixture/n)for n in names+['debug-unwritable.elf']])+'\n')
 result=subprocess.check_output([sdk/'lean','--root',src,driver],env=env,text=True);print(result,end='',flush=True);assert result==(here/'retain-portable.log').read_text(),repr((result,(here/'retain-portable.log').read_text()))
