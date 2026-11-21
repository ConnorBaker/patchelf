"""Optional source-licensor successor; reuse the frozen baseline replay verbatim."""
import argparse,gzip,hashlib,json,os,shutil,struct,subprocess,sys,tempfile,time
from pathlib import Path
p=argparse.ArgumentParser(add_help=False);p.add_argument('--baseline-imports');a,rest=p.parse_known_args();here=Path(__file__).resolve().parent;repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
base='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/'
def git(path):return subprocess.check_output(['git','-C',repo,'show','b1780f256:'+base+path])
def sha(b):return hashlib.sha256(b).hexdigest()
old=json.loads(gzip.decompress(git('manifest.json.gz')));routes=json.loads(git('routes.json'));new=json.loads(json.dumps(old));started=time.monotonic()
with tempfile.TemporaryDirectory(prefix='single-permit-package-',dir='/dev/shm') as td:
 t=Path(td);(t/'source').mkdir()
 for name in ['controls.json','cases.log']:(t/name).write_bytes(git(name))
 for r in routes.values():
  if 'local'in r:(t/r['local']).write_bytes(git(r['local']))
 prior=subprocess.check_output(['git','-C',repo,'show','3cac38854:'+base+'source/GroupSource.lean'])
 (t/'source/GroupSource.lean').write_bytes(prior)
 subprocess.run(['patch','-s','-p1'],input=(here/'source.patch').read_bytes(),cwd=t/'source',check=True)
 single='research/production-cli-parity/foreign-official-mips-pages/osabi-path/retained/header-licensor/SinglePermit.lean'
 data=subprocess.check_output(['git','-C',repo,'show','783b3d84d:'+single]);(t/'source/SinglePermit.lean').write_bytes(data)
 routes['GroupSource']={'local':'source/GroupSource.lean'};routes['SinglePermit']={'local':'source/SinglePermit.lean'}
 del routes['HeaderPermit'];del new['nodes']['HeaderPermit']
 routes['Header']={'commit':'b1780f256','path':'research/production-cli-parity/foreign-official-mips-pages/osabi-path/candidate/Header.lean'}
 node=new['nodes']['GroupSource'];node['imports']=[('SinglePermit' if n=='HeaderPermit' else n) for n in node['imports']]
 for n in ['GroupSource','SinglePermit']:
  b=(t/'source'/f'{n}.lean').read_bytes();new['nodes'][n]=dict(source=sha(b),physical=len(b.splitlines()),nonblank=sum(bool(x.strip()) for x in b.splitlines()),imports=node['imports'] if n=='GroupSource' else ['HeaderResource'])
 # Add an identity request on the genuinely occupied section at byte7.
 driver=t/'source/GroupFileCases.lean';driver.write_text(driver.read_text()+'''\nnamespace SingleIdentity\nprivate def run : IO Unit := do\n let dir := (← IO.getEnv "GROUP_CASE_DIR").getD "."\n let src ← IO.FS.readBinFile (dir++"/section")\n for force in [false,true] do\n  match OsAbiCheck.verifiedFile src "/nonexistent".toUTF8 force 0 with\n  | .error why => throw (IO.userError why)\n  | .ok out =>\n   IO.FS.writeBinFile s!"{dir}/outputs/identity-{force}" out.val\n   IO.println s!"single identity/{force}: ok {out.val.size}"\n#eval run\nend SingleIdentity\n''')
 b=driver.read_bytes();new['nodes']['GroupFileCases'].update(source=sha(b),physical=len(b.splitlines()),nonblank=sum(bool(x.strip()) for x in b.splitlines()))
 extra=json.loads((here/'controls.json').read_text());controls=json.loads((t/'controls.json').read_text());controls['inputs']['section']=extra['section'];controls['outputs'].update(extra['outputs']);(t/'controls.json').write_text(json.dumps(controls));(t/'cases.log').write_text((t/'cases.log').read_text()+'single identity/false: ok 71420\nsingle identity/true: ok 71420\n')
 (t/'routes.json').write_text(json.dumps(routes));(t/'manifest.json.gz').write_bytes(gzip.compress(json.dumps(new).encode()))
 changed={'SinglePermit','GroupSource','GroupFileCases'}
 while True:
  more={n for n,r in new['nodes'].items() if set(r['imports'])&changed};last=len(changed);changed|=more
  if len(changed)==last:break
 code=git('replay.py').decode();start=code.index('repo=Path(');end=code.index(';sdk=',start);code=code[:start]+'repo=Path('+repr(str(repo))+')'+code[end:]
 code=code.replace("inputs={'free':free", "section=bytearray(free);struct.pack_into('<II',section,struct.unpack_from('<I',section,32)[0]+36*40+16,7,1)\n inputs={'section':section,'free':free")
 if a.baseline_imports:
  tiers=[Path(x) for x in a.baseline_imports.split(':')]
  tiers.append(Path(rest[rest.index('--product')+1]))
  for n in new['nodes']:
   if n in changed or 'product'in routes[n]:continue
   rel=Path(*n.split('.'));f=next(q/rel.with_suffix('.olean') for q in tiers if(q/rel.with_suffix('.olean')).exists());assert sha(f.read_bytes())==old['nodes'][n]['olean'],n
  marker="   f=src/Path(*n.split('.')).with_suffix('.lean')"
  inject="""   if n not in changed:
    rel=Path(*n.split('.'));f=next(q/rel.with_suffix('.olean') for q in tiers if(q/rel.with_suffix('.olean')).exists())
    for ext in ['.olean','.olean.private','.olean.server','.ir']:
     q=f.with_suffix(ext)
     if ext[1:] in old['nodes'][n]:
      assert q.is_file() and sha(q.read_bytes())==old['nodes'][n][ext[1:]],(n,ext)
      shutil.copyfile(q,lib/rel.with_suffix(ext))
    done.add(n);return
"""
  assert code.count(marker)==1;code=code.replace(marker,inject+marker)
 code=code.replace('12 predictions and four source refusals match','14 predictions and four source refusals match')
 sys.argv=[str(t/'replay.py'),*rest]
 exec(compile(code,str(t/'replay.py'),'exec'),dict(__file__=str(t/'replay.py'),tiers=locals().get('tiers'),changed=changed,shutil=shutil,old=old))
 print(f'isolated successor elapsed {time.monotonic()-started:.3f}s; baseline remains immutable')
